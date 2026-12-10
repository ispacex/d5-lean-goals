#!/usr/bin/env python3
"""Check Lean files of the benchmark against a built group-dimension checkout.

usage:
  check.py --gd DIR --mode goal       [-j N] [--out results.json] [ids...]   # goals/<id>.lean: sorry only
  check.py --gd DIR --mode reference  [-j N] [--out results.json] [ids...]   # reference/<id>.lean: accepted
  check.py --gd DIR --mode candidates --dir DIR [-j N] [--out results.json]  # DIR/<key>.lean + DIR/manifest.json

Every file is compiled with `lake env lean` from the group-dimension checkout, after `#print axioms <name>` is
appended (and `#check @<name>` with pp.all), compiled with `lean --json`. A file is ACCEPTED when Lean exits 0,
reports no error, no `sorry` warning, the axioms report on OUR appended line lists nothing beyond propext,
Classical.choice, Quot.sound, no other message looks like an axioms report, and the target's full name and
pp.all type equal those of the goal file (checks/goal_types.json, written by `--mode goal`). In `goal` mode the
file must compile with the sorry of the target (it is the statement check).
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from answer import ALLOWED_AXIOMS, ROOT, load_goals  # noqa: E402

AX_RE = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.S)
TYPES_PATH = os.path.join(ROOT, 'checks', 'goal_types.json')


def run_lean(gd, path, timeout):
    """`lake env lean --json path` in its own process group (killed whole on timeout)."""
    p = subprocess.Popen(['lake', 'env', 'lean', '--json', path], cwd=gd, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True, start_new_session=True)
    try:
        out, err = p.communicate(timeout=timeout)
        return out, err, p.returncode
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, err = p.communicate()
        return out, err, 'timeout'


def check_text(gd, text, name, timeout, expected=None):
    """Compile `text` with our own commands appended:
        #print axioms NAME                      (line A)
        set_option pp.all true in #check @NAME   (lines A+1, A+2)
    Only messages positioned on those lines count as the axioms / type report. Accepted iff Lean exits 0, no
    error, no sorry warning, axioms within ALLOWED_AXIOMS, no other message that looks like an axioms report,
    and (when `expected` = {name, type} is given) the same full name and pp.all type as the goal file."""
    body = text.rstrip('\n') + '\n\n'
    a_line = body.count('\n') + 1
    body += f'#print axioms {name}\nset_option pp.all true in\n#check @{name}\n'
    with tempfile.NamedTemporaryFile('w', suffix='.lean', dir=os.path.join(gd, '.d5lg-tmp'), delete=False) as f:
        f.write(body)
        path = f.name
    t0 = time.time()
    out, err, rc = run_lean(gd, path, timeout)
    secs = round(time.time() - t0, 1)
    os.unlink(path)
    msgs = []
    for ln in out.split('\n'):
        ln = ln.strip()
        if ln.startswith('{'):
            try:
                msgs.append(json.loads(ln))
            except ValueError:
                pass
    lines_out = []
    for m in msgs:
        pos = m.get('pos') or {}
        lines_out.append(f"<file>:{pos.get('line')}:{pos.get('column')}: {m.get('severity')}: {m.get('data', '')}")
    if rc == 'timeout':
        lines_out.append(f'[timeout after {timeout} s]')
    if err.strip():
        lines_out.append(err.replace(path, '<file>').strip())
    output = '\n'.join(lines_out)
    # names of private declarations carry the (temporary) file's module name: make them file-independent
    norm = lambda s: re.sub(r'_private\.(?:«[^»]*»\.)*[A-Za-z0-9_]*tmp\w+\.', '_private.<file>.', s)  # noqa: E731
    line_of = lambda m: (m.get('pos') or {}).get('line')  # noqa: E731
    errors = [m for m in msgs if m.get('severity') == 'error']
    sorry = any(re.search(r"declaration uses [`']?sorry[`']?", m.get('data', '')) for m in msgs)
    axioms = full = typ = None
    spoof = False
    for m in msgs:
        data = m.get('data', '')
        ax = AX_RE.match(data)
        if ax:
            if line_of(m) == a_line and m.get('severity') == 'information':
                full = norm(ax.group(1))
                axioms = [x.strip() for x in (ax.group(2) or '').replace('\n', ' ').split(',') if x.strip()]
            else:
                spoof = True
        elif line_of(m) in (a_line + 1, a_line + 2) and m.get('severity') == 'information':
            typ = norm(data.strip())
    ok = (rc == 0 and not errors and not sorry and not spoof and axioms is not None
          and set(axioms) <= ALLOWED_AXIOMS and typ is not None)
    reason = None
    if expected and ok and (full != expected['name'] or typ != expected['type']):
        ok, reason = False, 'statement_changed'
    if not ok and reason is None:
        if rc == 'timeout':
            reason = 'timeout'
        elif errors or rc != 0:
            reason = 'compile_error'
        elif sorry:
            reason = 'sorry'
        elif spoof:
            reason = 'spoofed_report'
        elif axioms is None or typ is None:
            reason = 'no_axioms_report'
        else:
            reason = 'bad_axioms'
    return dict(ok=ok, reason=reason, rc=rc, seconds=secs, axioms=axioms, full_name=full, type=typ,
                sorry=sorry, n_errors=len(errors), output=output[-20000:])


def goal_types():
    return json.load(open(TYPES_PATH)) if os.path.exists(TYPES_PATH) else {}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gd', required=True)
    ap.add_argument('--mode', choices=['goal', 'reference', 'candidates'], required=True)
    ap.add_argument('--dir')
    ap.add_argument('-j', type=int, default=2)
    ap.add_argument('--timeout', type=int, default=900)
    ap.add_argument('--out')
    ap.add_argument('ids', nargs='*')
    a = ap.parse_args()
    gd = os.path.abspath(a.gd)
    os.makedirs(os.path.join(gd, '.d5lg-tmp'), exist_ok=True)
    _, goals = load_goals()
    jobs = []  # (key, goal, path)
    if a.mode == 'candidates':
        man = json.load(open(os.path.join(a.dir, 'manifest.json')))
        for key, gid in man.items():
            jobs.append((key, goals[gid], os.path.join(a.dir, key + '.lean')))
    else:
        sub = 'goals' if a.mode == 'goal' else 'reference'
        for gid in (a.ids or list(goals)):
            jobs.append((gid, goals[gid], os.path.join(ROOT, sub, gid + '.lean')))

    known = goal_types()
    lock = threading.Lock()

    def expected_for(g):
        """Full name and pp.all type of the target in the goal file (checks/goal_types.json, else compiled)."""
        with lock:
            if g['id'] in known:
                return known[g['id']]
        r = check_text(gd, open(os.path.join(ROOT, 'goals', g['id'] + '.lean')).read(), g['name'], a.timeout)
        if r['type'] is None or r['full_name'] is None:
            raise RuntimeError(f"goal {g['id']}: no type report\n{r['output'][-2000:]}")
        with lock:
            known[g['id']] = dict(name=r['full_name'], type=r['type'])
        return known[g['id']]

    def run(job):
        key, g, path = job
        if a.mode == 'goal':
            r = check_text(gd, open(path).read(), g['name'], a.timeout)
            # the statement must elaborate: no error, the sorry warning present, sorryAx among the target's
            # axioms, and the type report present
            r['ok'] = (r['rc'] == 0 and r['n_errors'] == 0 and r['sorry'] and r['type'] is not None
                       and r['axioms'] is not None and 'sorryAx' in r['axioms'])
            r['reason'] = None if r['ok'] else 'goal_does_not_elaborate'
        else:
            r = check_text(gd, open(path).read(), g['name'], a.timeout, expected=expected_for(g))
        r.update(key=key, goal=g['id'])
        print(f"{key}\t{g['id']}\t{'OK' if r['ok'] else 'FAIL ' + str(r['reason'])}\t{r['seconds']}s\t"
              f"axioms={r['axioms']}", flush=True)
        return r

    with cf.ThreadPoolExecutor(a.j) as ex:
        res = list(ex.map(run, jobs))
    if a.out:
        json.dump(res, open(a.out, 'w'), indent=1, ensure_ascii=False)
        if a.mode == 'goal':
            types = {r['goal']: dict(name=r['full_name'], type=r['type']) for r in res if r['ok']}
            json.dump(types, open(os.path.join(os.path.dirname(a.out), 'goal_types.json'), 'w'), indent=1,
                      ensure_ascii=False)
    bad = [r for r in res if not r['ok']]
    print(f'{len(res) - len(bad)}/{len(res)} ok', flush=True)
    sys.exit(0)


if __name__ == '__main__':
    main()
