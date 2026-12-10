#!/usr/bin/env python3
"""Check Lean files of the benchmark against a built group-dimension checkout.

usage:
  check.py --gd DIR --mode goal       [-j N] [--out results.json] [ids...]   # goals/<id>.lean: sorry only
  check.py --gd DIR --mode reference  [-j N] [--out results.json] [ids...]   # reference/<id>.lean: accepted
  check.py --gd DIR --mode candidates --dir DIR [-j N] [--out results.json]  # DIR/<key>.lean + DIR/manifest.json

Every file is compiled with `lake env lean` from the group-dimension checkout, after `#print axioms <name>` is
appended. A file is ACCEPTED when Lean exits 0, reports no error, no `sorry` warning, and the target depends
on no axiom beyond propext, Classical.choice, Quot.sound. In `goal` mode the file must compile with exactly the
sorry of the target (it is the statement check).
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from answer import ALLOWED_AXIOMS, ROOT, load_goals  # noqa: E402

AX_RE = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", re.M | re.S)


def check_text(gd, text, name, timeout):
    """Compile `text` (+ #print axioms) in the gd checkout. Returns a dict."""
    with tempfile.NamedTemporaryFile('w', suffix='.lean', dir=os.path.join(gd, '.d5lg-tmp'), delete=False) as f:
        f.write(text.rstrip('\n') + f'\n\n#print axioms {name}\n')
        path = f.name
    t0 = time.time()
    try:
        p = subprocess.run(['lake', 'env', 'lean', path], cwd=gd, capture_output=True, text=True,
                           timeout=timeout)
        out, rc = p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired as e:
        out = ((e.stdout or b'').decode(errors='replace') if isinstance(e.stdout, bytes) else (e.stdout or ''))
        out, rc = out + f'\n[timeout after {timeout} s]', 'timeout'
    secs = round(time.time() - t0, 1)
    os.unlink(path)
    out = out.replace(path, '<file>')
    errors = [ln for ln in out.split('\n') if re.match(r'^<file>:\d+:\d+: error', ln)]
    sorry = bool(re.search(r"declaration uses [`']?sorry[`']?", out))
    axioms = None
    for m in AX_RE.finditer(out):
        full = m.group(1)
        if full == name or full.endswith('.' + name):
            axioms = [a.strip() for a in (m.group(2) or '').replace('\n', ' ').split(',') if a.strip()]
    ok = (rc == 0 and not errors and not sorry and axioms is not None
          and set(axioms) <= ALLOWED_AXIOMS)
    reason = None
    if not ok:
        if rc == 'timeout':
            reason = 'timeout'
        elif errors or rc != 0:
            reason = 'compile_error'
        elif sorry:
            reason = 'sorry'
        elif axioms is None:
            reason = 'no_axioms_report'
        else:
            reason = 'bad_axioms'
    return dict(ok=ok, reason=reason, rc=rc, seconds=secs, axioms=axioms, sorry=sorry,
                n_errors=len(errors), output=out[-20000:])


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

    def run(job):
        key, g, path = job
        r = check_text(gd, open(path).read(), g['name'], a.timeout)
        if a.mode == 'goal':
            # the statement must elaborate: no error, the sorry warning present, sorryAx among the axioms
            r['ok'] = (r['rc'] in (0,) and r['n_errors'] == 0 and r['sorry']
                       and r['axioms'] is not None and 'sorryAx' in r['axioms'])
            r['reason'] = None if r['ok'] else 'goal_does_not_elaborate'
        r.update(key=key, goal=g['id'])
        print(f"{key}\t{g['id']}\t{'OK' if r['ok'] else 'FAIL ' + str(r['reason'])}\t{r['seconds']}s\t"
              f"axioms={r['axioms']}", flush=True)
        return r

    with cf.ThreadPoolExecutor(a.j) as ex:
        res = list(ex.map(run, jobs))
    if a.out:
        json.dump(res, open(a.out, 'w'), indent=1, ensure_ascii=False)
    bad = [r for r in res if not r['ok']]
    print(f'{len(res) - len(bad)}/{len(res)} ok', flush=True)
    sys.exit(0)


if __name__ == '__main__':
    main()
