#!/usr/bin/env python3
"""Results tables from results/*.jsonl (Markdown).

An attempt is a model answer; records with reason `api_error` (the provider failed, no answer) are not
attempts, whatever their `attempt` field says (runs before 2026-12-10 03:00 UTC numbered them as attempts).
"""
import collections
import glob
import json
import os
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
goals = json.load(open(os.path.join(root, 'goals.json')))['goals']
tier_of = {g['id']: g['tier'] for g in goals}
tiers = collections.Counter(tier_of.values())
order = ['easy', 'medium', 'hard', 'research']
by = collections.defaultdict(list)
api = collections.Counter()
for p in sorted(glob.glob(os.path.join(root, 'results', '*.jsonl'))):
    for ln in open(p):
        if ln.strip():
            r = json.loads(ln)
            if r.get('reason') == 'api_error':
                api[r['model']] += 1
            else:
                by[r['model']].append(r)


def answers(rs, gid):
    return [r for r in rs if r['goal'] == gid]


print('| model | solved | ' + ' | '.join(f'{t} ({tiers[t]})' for t in order) +
      ' | answers | answers per goal (max) | prompt tok | completion tok | API failures |')
print('|---|---|' + '---|' * len(order) + '---|---|---|---|---|')
for m, rs in sorted(by.items(), key=lambda kv: -len({r['goal'] for r in kv[1] if r['success']})):
    solved = {r['goal'] for r in rs if r['success']}
    cells = [str(sum(1 for x in solved if tier_of[x] == t)) for t in order]
    per = max(len(answers(rs, g['id'])) for g in goals)
    pin = sum(r.get('prompt_tokens') or 0 for r in rs)
    pout = sum(r.get('completion_tokens') or 0 for r in rs)
    print(f'| {m} | **{len(solved)}/35** | ' + ' | '.join(cells) +
          f' | {len(rs)} | {per} | {pin / 1e6:.2f} M | {pout / 1e6:.2f} M | {api[m]} |')

if '--goals' in sys.argv:
    print()
    models = sorted(by)
    print('| goal | tier | ' + ' | '.join(models) + ' |')
    print('|---|---|' + '---|' * len(models))
    for g in goals:
        cells = []
        for m in models:
            a = answers(by[m], g['id'])
            ok = [i + 1 for i, r in enumerate(a) if r['success']]
            cells.append(f'✔ {ok[0]}' if ok else (f'✘ {len(a)}' if a else '—'))
        print(f"| {g['id']} `{g['name']}` | {g['tier']} | " + ' | '.join(cells) + ' |')
    print('\n✔ k: accepted at the k-th answer; ✘ n: n answers, none accepted.')
if '--reasons' in sys.argv:
    print()
    for m, rs in by.items():
        print(m, dict(collections.Counter(r['reason'] or 'accepted' for r in rs)))
