#!/usr/bin/env python3
"""Collect every accepted proof from results/*.transcripts into one directory for a final re-check with the
current checker (harness/check.py --mode candidates), so that all reported successes pass the same checks.

  tools/recheck.py collect DIR      # DIR/<model>__<goal>.lean + manifest.json
  tools/recheck.py verify RESULTS   # results.json of check.py: prints and fails on any rejection
"""
import glob
import json
import os
import re
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if sys.argv[1] == 'collect':
    d = sys.argv[2]
    os.makedirs(d, exist_ok=True)
    man = {}
    for p in sorted(glob.glob(os.path.join(root, 'results', '*.transcripts', '*.json'))):
        t = json.load(open(p))
        if not (t.get('solved') and t.get('proof')):
            continue
        key = re.sub(r'[^A-Za-z0-9_.-]+', '_', t['model']) + '__' + t['goal']
        open(os.path.join(d, key + '.lean'), 'w').write(t['proof'])
        man[key] = t['goal']
    json.dump(man, open(os.path.join(d, 'manifest.json'), 'w'), indent=1)
    print(len(man), 'accepted proofs collected')
else:
    res = json.load(open(sys.argv[2]))
    bad = [r for r in res if not r['ok']]
    for r in res:
        print(('ok  ' if r['ok'] else 'BAD ') + r['key'], r['reason'] or '', r['axioms'])
    print(f'{len(res) - len(bad)}/{len(res)} re-accepted')
    sys.exit(1 if bad else 0)
