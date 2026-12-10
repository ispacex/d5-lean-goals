#!/usr/bin/env python3
"""Run a prover model on the d5-lean-goals benchmark.

The loop for every goal: the model gets the goal file, answers with a Lean block; the answer is checked
statically (no sorry/admit/axiom/...), spliced under the goal's own statement and compiled with `lake env lean`
(+ `#print axioms`). On failure the compiler's errors go back to the model, up to --attempts answers per goal.
Goals run in rounds: all open goals get their k-th answer, then one batch check (a tm job, or local).

One JSON line per attempt goes to --out (goal, model, attempt, success, reason, tokens, seconds).

Providers:
  openai   any OpenAI-compatible /chat/completions: vLLM, Mistral API, ... (--base-url, --api-key-file)
  omos     Open Math OS chat (Platform API, wiki 898): one chat per goal, the platform's agent answers
Checkers:
  local    a built group-dimension checkout (--gd, see harness/setup_gd.sh)
  tm       a tm job on kimmy per round (needs the `tm` CLI; MATH infra)

Examples:
  # self-hosted Leanstral behind vLLM, checking on the same machine
  harness/run.py --provider openai --base-url http://localhost:8000/v1 --model mistralai/Leanstral-1.5-119B-A6B \
      --checker local --gd ./gd --out results/leanstral-1.5.jsonl
"""
import argparse
import concurrent.futures as cf
import datetime as dt
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from answer import ROOT, extract_code, goal_text, load_goals, splice, static_problems  # noqa: E402

SYSTEM = (
    "You are an expert in Lean 4 and Mathlib. You prove theorems in an existing research formalization. "
    "You cannot run Lean yourself; your proof will be compiled and the errors, if any, sent back to you.")

TASK = """Toolchain: Lean {toolchain}, Mathlib as pinned by the project group-dimension (commit {rev}).

Below is a Lean file from that project, cut right after the statement of `{name}`, whose proof is `sorry`.
Everything above the statement compiles and may be used, together with everything it imports.

Write a proof of `{name}`. Reply with ONE ```lean code block that contains `theorem {name}` with its statement
unchanged and a complete proof. You may put auxiliary lemmas before it in the same block. Do not repeat the rest
of the file (if you do, only new `theorem`/`lemma` declarations are kept). Not allowed: sorry, admit, axiom, native_decide, new instances/notation/macros/variables,
namespace/section/end, top-level `open` (use `open ... in` inside the proof or full names), set_option other
than maxHeartbeats/maxRecDepth. Only propext, Classical.choice and Quot.sound may appear in `#print axioms`.

```lean
{file}```
"""

FEEDBACK = """Lean rejected this answer ({reason}).
{details}
Line numbers count from the top of the whole file; your auxiliary lemmas (if any) start at line {hl}, then
comes the statement of `{name}` and your proof. Fix the proof and reply again with ONE complete ```lean block
(auxiliary lemmas + `theorem {name}` with its statement unchanged)."""


UA = 'd5-lean-goals-harness/0.1'


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat(timespec='seconds')


# ---------------------------------------------------------------- providers

class OpenAIProvider:
    def __init__(self, a):
        self.base = a.base_url.rstrip('/')
        self.model = a.model
        self.key = None
        if a.api_key_file:
            with open(os.path.expanduser(a.api_key_file)) as f:
                self.key = f.read().strip()
        elif a.api_key_env:
            self.key = os.environ[a.api_key_env]
        self.max_tokens = a.max_tokens
        self.temperature = a.temperature
        self.reasoning_effort = a.reasoning_effort
        self.timeout = a.request_timeout

    def new_conversation(self, goal):
        return {'messages': [{'role': 'system', 'content': SYSTEM}]}

    def ask(self, conv, text):
        """Send `text` as the next user message. The conversation keeps the first task and only the last
        answer + feedback (so the prompt does not grow with the attempts)."""
        msgs = conv['messages']
        if len(msgs) > 3:  # system, task, answer, feedback, ... -> keep system, task, last answer
            msgs[:] = msgs[:2] + msgs[-1:]
        msgs.append({'role': 'user', 'content': text})
        body = {'model': self.model, 'messages': msgs, 'max_tokens': self.max_tokens}
        if self.temperature is not None:
            body['temperature'] = self.temperature
        if self.reasoning_effort:
            body['reasoning_effort'] = self.reasoning_effort
        headers = {'content-type': 'application/json', 'user-agent': UA}
        if self.key:
            headers['authorization'] = 'Bearer ' + self.key
        t0 = time.time()
        last = None
        for attempt in range(6):
            req = urllib.request.Request(self.base + '/chat/completions', json.dumps(body).encode(), headers)
            try:
                with urllib.request.urlopen(req, timeout=self.timeout) as r:
                    d = json.load(r)
                break
            except urllib.error.HTTPError as e:
                last = f'HTTP {e.code}: {e.read()[:500].decode(errors="replace")}'
                if e.code in (429, 500, 502, 503, 504):
                    time.sleep(10 * (attempt + 1))
                    continue
                raise RuntimeError(last)
            except (urllib.error.URLError, TimeoutError, ConnectionError) as e:
                last = repr(e)
                time.sleep(10 * (attempt + 1))
        else:
            raise RuntimeError(last)
        msg = d['choices'][0]['message']
        content = msg.get('content')
        if isinstance(content, list):  # Mistral reasoning models: [{type: thinking}, {type: text}]
            content = ''.join(c.get('text', '') for c in content if c.get('type') == 'text')
        content = content or ''
        # an empty answer (all budget spent on reasoning) must still be a non-empty assistant message
        msgs.append({'role': 'assistant', 'content': content or '(no answer)'})
        u = d.get('usage') or {}
        return content, dict(prompt_tokens=u.get('prompt_tokens'), completion_tokens=u.get('completion_tokens'),
                             reasoning_tokens=(u.get('completion_tokens_details') or {}).get('reasoning_tokens'),
                             finish_reason=d['choices'][0].get('finish_reason'),
                             model_seconds=round(time.time() - t0, 1))


class OmosProvider:
    """Open Math OS chat: the platform's agent (with its own VM tools) answers in a chat per goal."""
    TEAM = 'o-f2948f92-ff03-4a36-b157-26d08ad4dd99'

    def __init__(self, a):
        self.model = a.model
        self.effort = a.reasoning_effort or 'max'
        self.project = a.omos_project
        self.key_file = os.path.expanduser(a.api_key_file or '~/work/math/.openmath-api-key')
        self.turn_timeout = a.request_timeout

    def call(self, op, body):
        with open(self.key_file) as f:
            key = f.read().strip()
        req = urllib.request.Request('https://os.openmathmodel.org/v1/' + op, json.dumps(body).encode(),
                                     {'content-type': 'application/json', 'authorization': 'Bearer ' + key,
                                      'user-agent': UA})
        for attempt in range(40):
            try:
                with urllib.request.urlopen(req, timeout=120) as r:
                    return json.load(r)
            except urllib.error.HTTPError as e:
                if e.code == 409:  # VM asleep
                    self.call('wake', {'team': self.TEAM})
                    time.sleep(20)
                    continue
                if e.code in (429, 500, 502, 503, 504):
                    # 503 also when the VM runs its maximum of chats at once: wait for one to finish
                    time.sleep(min(60, 15 * (attempt + 1)))
                    continue
                raise RuntimeError(f'omos {op}: HTTP {e.code} {e.read()[:300]!r}')
            except (urllib.error.URLError, TimeoutError, ConnectionError):
                time.sleep(15 * (attempt + 1))
        raise RuntimeError(f'omos {op}: gave up')

    def new_conversation(self, goal):
        s = self.call('chat_create', {'team': self.TEAM, 'project': self.project,
                                      'title': f'd5-lean-goals {goal["id"]} {self.model}'})
        return {'session': s['session'], 'seq': -1}

    def ask(self, conv, text):
        text = ('Answer from your own knowledge: do not use tools, do not run commands, do not read or write '
                'files.\n\n' + text)
        base = dict(team=self.TEAM, project=self.project, session=conv['session'])
        self.call('chat_say', dict(base, text=text, model=self.model, reasoning_effort=self.effort))
        t0 = time.time()
        recs = []
        done = False
        while time.time() - t0 < self.turn_timeout and not done:
            time.sleep(20)
            while True:  # page on from where the last poll stopped
                q = dict(base, limit=200)
                if conv.get('after'):
                    q['after'] = conv['after']
                h = self.call('session_history', q)
                for r in h.get('records', []):
                    if r['seq'] > conv['seq']:
                        conv['seq'] = r['seq']
                        if not r['kind'].endswith('_delta'):
                            recs.append(r)
                        if r['kind'] == 'turn_complete':
                            done = True
                if not h.get('next'):
                    break
                conv['after'] = h['next']
        if not done:
            try:
                self.call('chat_stop', base)
            except RuntimeError:
                pass
        calls = [r for r in recs if r['kind'] == 'model_call']
        texts = [r['text'] for r in recs if r['kind'] == 'assistant']
        tools = [r for r in recs if r['kind'] not in ('model_call', 'assistant', 'reasoning', 'turn_complete',
                                                      'user', 'delivered')]
        return '\n\n'.join(texts), dict(
            prompt_tokens=sum(r.get('input_tokens') or 0 for r in calls),
            completion_tokens=sum(r.get('output_tokens') or 0 for r in calls),
            model_calls=len(calls), tool_records=len(tools),
            served_by=sorted({r.get('served_by') for r in calls if r.get('served_by')}),
            finish_reason='turn_complete' if done else 'turn_timeout',
            model_seconds=round(time.time() - t0, 1))


# ---------------------------------------------------------------- checkers

def check_local(a, cands):
    """cands: {key: (goal, text)} -> {key: result}"""
    d = tempfile.mkdtemp(prefix='d5lg-')
    man = {}
    for key, (g, text) in cands.items():
        open(os.path.join(d, key + '.lean'), 'w').write(text)
        man[key] = g['id']
    json.dump(man, open(os.path.join(d, 'manifest.json'), 'w'))
    out = os.path.join(d, 'results.json')
    subprocess.run([sys.executable, os.path.join(ROOT, 'harness', 'check.py'), '--gd', a.gd, '--mode', 'candidates',
                    '--dir', d, '-j', str(a.check_jobs), '--out', out], check=True)
    return {r['key']: r for r in json.load(open(out))}


def check_tm(a, cands, tag):
    """One tm job on kimmy checks the round. The candidates travel in the job's tree (untracked files)."""
    rel = os.path.join('runs', tag)
    d = os.path.join(ROOT, rel)
    os.makedirs(d, exist_ok=True)
    man = {}
    for key, (g, text) in cands.items():
        open(os.path.join(d, key + '.lean'), 'w').write(text)
        man[key] = g['id']
    json.dump(man, open(os.path.join(d, 'manifest.json'), 'w'))
    tm = os.path.expanduser(a.tm)
    name = 'd5lg_' + re.sub(r'[^A-Za-z0-9]+', '_', tag.split('-', 2)[-1])[-24:]
    cmd = [tm, 'submit', '--name', name, '--cores', str(a.check_jobs),
           '--mem', a.tm_mem, '--cache', 'mikh', '--runner', 'kimmy', '--untracked', '--wait']
    if a.issue:
        cmd += ['--issue', a.issue]
    cmd.append(f'D5LG_J={a.check_jobs} bash harness/tm_check.sh candidates {rel}')
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    m = re.search(r'SUBMITTED: (\S+)', p.stdout + p.stderr)
    if not m:
        raise RuntimeError('tm submit failed: ' + (p.stdout + p.stderr)[-2000:])
    job = m.group(1)
    dest = os.path.join(ROOT, 'remote-results', job)
    subprocess.run([tm, 'fetch', job, dest], cwd=ROOT, capture_output=True, text=True)
    res_path = None
    for dp, _, fn in os.walk(dest):
        if 'results-candidates.json' in fn:
            res_path = os.path.join(dp, 'results-candidates.json')
    if not res_path:
        raise RuntimeError(f'tm job {job}: no results-candidates.json (see remote-results/{job})')
    return {r['key']: dict(r, tm_job=job) for r in json.load(open(res_path))}


# ---------------------------------------------------------------- the loop

def short_errors(out, limit=6000):
    lines = [ln for ln in out.split('\n') if ln.strip() and 'declaration uses' not in ln]
    s = '\n'.join(lines)
    return s if len(s) <= limit else s[:limit] + '\n[... truncated]'


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--provider', choices=['openai', 'omos'], required=True)
    ap.add_argument('--model', required=True)
    ap.add_argument('--label', help='name of the model in the results (default: --model)')
    ap.add_argument('--base-url', default='http://localhost:8000/v1')
    ap.add_argument('--api-key-file')
    ap.add_argument('--api-key-env')
    ap.add_argument('--omos-project', default='p-1e5677377ede40689e11c21ebc35495a')
    ap.add_argument('--max-tokens', type=int, default=32768)
    ap.add_argument('--temperature', type=float)
    ap.add_argument('--reasoning-effort')
    ap.add_argument('--request-timeout', type=int, default=1800)
    ap.add_argument('--attempts', type=int, default=8)
    ap.add_argument('--parallel', type=int, default=6, help='model requests at a time')
    ap.add_argument('--checker', choices=['local', 'tm'], required=True)
    ap.add_argument('--gd', default=os.path.join(ROOT, 'gd'))
    ap.add_argument('--check-jobs', type=int, default=4)
    ap.add_argument('--tm', default='~/work/math/tm/bin/tm')
    ap.add_argument('--tm-mem', default='12G')
    ap.add_argument('--issue', default='MATH-753')
    ap.add_argument('--out', required=True)
    ap.add_argument('--transcripts', help='directory for full conversations (default: next to --out)')
    ap.add_argument('--price-in', type=float, default=0.0, help='USD per 1M prompt tokens (budget guard)')
    ap.add_argument('--price-out', type=float, default=0.0, help='USD per 1M completion tokens')
    ap.add_argument('--budget-usd', type=float, default=0.0, help='stop starting new rounds past this')
    ap.add_argument('goals', nargs='*', help='goal ids (default: all)')
    a = ap.parse_args()
    label = a.label or a.model
    meta, goals = load_goals()
    ids = a.goals or list(goals)
    toolchain = open(os.path.join(ROOT, 'lean-toolchain')).read().strip() if os.path.exists(
        os.path.join(ROOT, 'lean-toolchain')) else 'v4.35.0'
    prov = OpenAIProvider(a) if a.provider == 'openai' else OmosProvider(a)
    tdir = a.transcripts or os.path.splitext(a.out)[0] + '.transcripts'
    os.makedirs(tdir, exist_ok=True)
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    runid = dt.datetime.now().strftime('%Y%m%d-%H%M%S') + '-' + re.sub(r'[^A-Za-z0-9]+', '-', label)[:30]

    # resume: goals already solved / exhausted in --out are skipped
    state = {gid: dict(conv=None, attempts=0, solved=False, last=None, transcript=[]) for gid in ids}
    if os.path.exists(a.out):
        for ln in open(a.out):
            r = json.loads(ln)
            if r['model'] == label and r['goal'] in state and r.get('attempt') is None:
                state[r['goal']]['api_errors'] = state[r['goal']].get('api_errors', 0) + 1
            if r['model'] == label and r['goal'] in state and r.get('attempt'):
                s = state[r['goal']]
                s['attempts'] = max(s['attempts'], r['attempt'])
                s['solved'] = s['solved'] or r['success']
        for gid, s in state.items():
            if not s['solved'] and 0 < s['attempts'] < a.attempts:
                print(f'note: {gid} has {s["attempts"]} earlier attempts without their conversation; '
                      'it restarts from the task', flush=True)
    spent = {'in': 0, 'out': 0}

    def cost():
        return spent['in'] / 1e6 * a.price_in + spent['out'] / 1e6 * a.price_out

    def ask(gid):
        s = state[gid]
        g = goals[gid]
        try:
            if s['conv'] is None:
                s['conv'] = prov.new_conversation(g)
                text = TASK.format(toolchain=toolchain, rev=meta['group_dimension_rev'][:12], name=g['name'],
                                   file=goal_text(g))
                if s.get('feedback'):  # a restarted conversation still gets the last errors
                    text += '\n\nAn earlier answer was rejected:\n' + s['feedback']
            else:
                text = s['feedback']
            reply, usage = prov.ask(s['conv'], text)
            if usage.get('finish_reason') == 'turn_timeout':
                s['conv'] = None  # a stopped OMOS turn may still post records: never reuse that chat
        except Exception as e:  # noqa: BLE001
            s['conv'] = None
            return gid, None, dict(error=str(e)[:1000])
        s['transcript'].append({'role': 'user', 'content': text})
        s['transcript'].append({'role': 'assistant', 'content': reply, 'usage': usage})
        return gid, reply, usage

    for rnd in range(1, a.attempts + 4):
        todo = [gid for gid in ids if not state[gid]['solved'] and state[gid]['attempts'] < a.attempts]
        if not todo:
            break
        if a.budget_usd and cost() >= a.budget_usd:
            print(f'budget reached (${cost():.2f}); stopping before round {rnd}', flush=True)
            break
        print(f'[{now()}] round {rnd}: {len(todo)} goals', flush=True)
        replies = {}
        with cf.ThreadPoolExecutor(a.parallel) as ex:
            for gid, reply, usage in ex.map(ask, todo):
                replies[gid] = (reply, usage)
                spent['in'] += usage.get('prompt_tokens') or 0
                spent['out'] += usage.get('completion_tokens') or 0
        cands, recs = {}, {}
        for gid in todo:
            s, g = state[gid], goals[gid]
            reply, usage = replies[gid]
            k = s['attempts'] + 1
            s['attempts'] = k
            rec = dict(goal=gid, tier=g['tier'], model=label, provider=a.provider, attempt=k, success=False,
                       reason=None, time=now(), run=runid, **{x: usage.get(x) for x in (
                           'prompt_tokens', 'completion_tokens', 'reasoning_tokens', 'model_seconds',
                           'finish_reason', 'model_calls', 'tool_records', 'served_by') if x in usage})
            recs[gid] = rec
            if reply is None:
                rec['reason'] = 'api_error'
                rec['error'] = usage.get('error')
                s['api_errors'] = s.get('api_errors', 0) + 1
                if s['api_errors'] <= 3:
                    # an API failure is not the model's answer: it does not use up an attempt
                    s['attempts'] = k - 1
                    rec['attempt'] = None
                s['conv'] = None  # start over with the task (and the last errors, if any)
                continue
            code = extract_code(reply)
            if code is None:
                rec['reason'] = 'no_code'
                s['feedback'] = FEEDBACK.format(reason='no ```lean block found', details='', hl='?',
                                                name=g['name'])
                continue
            text, hl, err, probs = splice(g, code)
            if err:
                rec['reason'] = 'no_target'
                s['feedback'] = FEEDBACK.format(reason=err, details='', hl='?', name=g['name'])
                continue
            if probs:
                rec['reason'] = 'forbidden'
                rec['detail'] = probs
                s['feedback'] = FEEDBACK.format(reason='rejected before compiling',
                                                details='\n'.join(probs), hl='?', name=g['name'])
                continue
            s['hl'] = hl
            cands[f'{gid}-a{k}'] = (g, text)
        if cands:
            t0 = time.time()
            for attempt in range(3):
                try:
                    res = check_local(a, cands) if a.checker == 'local' else check_tm(a, cands, f'{runid}/r{rnd}')
                    break
                except Exception as e:  # noqa: BLE001
                    print(f'  check failed ({e}); retrying', flush=True)
                    time.sleep(60)
            else:
                raise RuntimeError('checking failed three times')
            print(f'  checked {len(cands)} in {time.time() - t0:.0f} s', flush=True)
            for key, r in res.items():
                gid = key.rsplit('-a', 1)[0]
                rec, s, g = recs[gid], state[gid], goals[gid]
                rec['check_seconds'] = r['seconds']
                rec['axioms'] = r['axioms']
                if r.get('tm_job'):
                    rec['tm_job'] = r['tm_job']
                if r['ok']:
                    rec['success'] = True
                    s['solved'] = True
                    s['proof'] = cands[key][1]
                else:
                    rec['reason'] = r['reason']
                    s['feedback'] = FEEDBACK.format(
                        reason=r['reason'],
                        details='```\n' + short_errors(r['output']) + '\n```' + (
                            f"\nAxioms reported: {r['axioms']}" if r['reason'] == 'bad_axioms' else ''),
                        hl=s.get('hl', '?'), name=g['name'])
        with open(a.out, 'a') as f:
            for gid in todo:
                f.write(json.dumps(recs[gid], ensure_ascii=False) + '\n')
        for gid in todo:
            s = state[gid]
            json.dump(dict(goal=gid, model=label, solved=s['solved'], attempts=s['attempts'],
                           proof=s.get('proof'), messages=s['transcript']),
                      open(os.path.join(tdir, f'{gid}.{runid}.json'), 'w'), indent=1, ensure_ascii=False)
        solved = sum(1 for s in state.values() if s['solved'])
        print(f'  after round {rnd}: {solved}/{len(ids)} solved; tokens in {spent["in"]} out {spent["out"]}'
              + (f'; ~${cost():.2f}' if a.price_in or a.price_out else ''), flush=True)
    solved = sum(1 for s in state.values() if s['solved'])
    print(f'{label}: {solved}/{len(ids)} solved', flush=True)


if __name__ == '__main__':
    main()
