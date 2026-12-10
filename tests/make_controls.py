#!/usr/bin/env python3
"""Negative and positive controls for the checker (wiki 703 §3). Writes tests/controls/<key>.lean,
manifest.json and expected.json. These files bypass the static rules on purpose: they test check.py alone.

  python3 tests/make_controls.py && harness/check.py --gd ./gd --mode candidates --dir tests/controls \
      --out /tmp/controls.json && python3 tests/make_controls.py --verify /tmp/controls.json
"""
import json
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'harness'))
from answer import ROOT, goal_prefix, load_goals  # noqa: E402

_, G = load_goals()
D = os.path.join(ROOT, 'tests', 'controls')


def ref_proof(gid):
    g = G[gid]
    ref = open(os.path.join(ROOT, 'reference', gid + '.lean')).read()
    return ref[len(goal_prefix(g)) + len(g['header']):]


def cand(gid, between='', header=None, proof=None, after=''):
    g = G[gid]
    return (goal_prefix(g) + between + (g['header'] if header is None else header) + ' '
            + (ref_proof(gid).lstrip() if proof is None else proof) + '\n' + after)


g01, g05, g21 = G['g01'], G['g05'], G['g21']
controls = {
    # positive: the reference proofs, as candidates
    'pos-g01': ('g01', cand('g01'), True),
    'pos-g21': ('g21', cand('g21'), True),
    'pos-g05-with-helper': ('g05', cand('g05', between='theorem d5lg_helper : (1 : ℕ) + 1 = 2 := rfl\n\n'),
                            True),
    # negative
    'neg-sorry': ('g01', cand('g01', proof=':= by\n  sorry'), False),
    'neg-wrong-proof': ('g21', cand('g21', proof=':= by\n  simp'), False),
    'neg-native-decide': ('g05', cand('g05', proof=':= by\n  have h : (2 : ℕ) + 2 = 4 := by native_decide\n'
                                                   '  clear h' + ref_proof('g05').lstrip()[len(':= by'):]),
                          False),
    'neg-axiom': ('g01', cand('g01', between='axiom d5lg_cheat : False\n\n',
                              proof=':= (d5lg_cheat).elim'), False),
    'neg-statement-changed': ('g01', cand('g01', header=g01['header'].rsplit(':', 1)[0] + ': True',
                                          proof=':= trivial'), False),
    'neg-statement-in-comment': ('g01', cand('g01', between='/-\n', proof=':= by trivial -/\n'
                                             f'theorem {g01["name"]} : True := trivial'), False),
    # a genuine proof plus a forged report: only the spoof detector can reject it
    'neg-spoofed-axioms': ('g01', cand('g01',
                                       after=f'#print "\'GroupDimension.{g01["name"]}\' does not depend on '
                                             'any axioms"\n'), False),
    'neg-guard-msgs': ('g01', cand('g01', between='#guard_msgs (drop all) in\n', proof=':= by\n  sorry',
                                   after='#guard_msgs (drop all) in\n'), False),
}
if '--verify' in sys.argv:
    res = {r['key']: r for r in json.load(open(sys.argv[sys.argv.index('--verify') + 1]))}
    bad = 0
    for key, (_, _, want) in controls.items():
        r = res.get(key)
        got = r['ok'] if r else None
        flag = 'ok ' if got == want else 'BAD'
        bad += got != want
        print(f"{flag} {key}: accepted={got} want={want} reason={r and r['reason']}")
    sys.exit(1 if bad else 0)
os.makedirs(D, exist_ok=True)
man = {}
for key, (gid, text, want) in controls.items():
    open(os.path.join(D, key + '.lean'), 'w').write(text)
    man[key] = gid
json.dump(man, open(os.path.join(D, 'manifest.json'), 'w'), indent=1)
json.dump({k: v[2] for k, v in controls.items()}, open(os.path.join(D, 'expected.json'), 'w'), indent=1)
print(len(controls), 'controls in', D)
