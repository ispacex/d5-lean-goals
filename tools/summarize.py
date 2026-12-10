#!/usr/bin/env python3
"""Results table from results/*.jsonl: per model solved goals by tier, attempts and tokens (Markdown)."""
import collections
import glob
import json
import os
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
goals = json.load(open(os.path.join(root, 'goals.json')))['goals']
tiers = collections.Counter(g['tier'] for g in goals)
order = ['easy', 'medium', 'hard', 'research']
recs = []
for p in sorted(glob.glob(os.path.join(root, 'results', '*.jsonl'))):
    recs += [json.loads(ln) for ln in open(p) if ln.strip()]
by = collections.defaultdict(list)
api_errors = collections.Counter()
for r in recs:
    if r.get('attempt') is None:  # an API failure that did not count as an attempt
        api_errors[r['model']] += 1
        continue
    by[r['model']].append(r)

print('| model | solved | ' + ' | '.join(f'{t} ({tiers[t]})' for t in order) +
      ' | attempts | prompt tok | completion tok |')
print('|---|---|' + '---|' * len(order) + '---|---|---|')
for m, rs in sorted(by.items(), key=lambda kv: -len({r['goal'] for r in kv[1] if r['success']})):
    solved = {r['goal'] for r in rs if r['success']}
    tried = {r['goal'] for r in rs}
    tier_of = {g['id']: g['tier'] for g in goals}
    cells = [f"{sum(1 for x in solved if tier_of[x] == t)}" for t in order]
    pin = sum(r.get('prompt_tokens') or 0 for r in rs)
    pout = sum(r.get('completion_tokens') or 0 for r in rs)
    print(f'| {m} | **{len(solved)}/{len(tried)}** | ' + ' | '.join(cells) +
          f' | {len(rs)} | {pin / 1e6:.2f} M | {pout / 1e6:.2f} M |')

if '--goals' in sys.argv:
    print()
    models = sorted(by)
    print('| goal | tier | ' + ' | '.join(models) + ' |')
    print('|---|---|' + '---|' * len(models))
    for g in goals:
        cells = []
        for m in models:
            rs = [r for r in by[m] if r['goal'] == g['id']]
            ok = [r['attempt'] for r in rs if r['success']]
            cells.append(f'✔ {min(ok)}' if ok else ('✘ ' + str(len(rs)) if rs else '—'))
        print(f"| {g['id']} `{g['name']}` | {g['tier']} | " + ' | '.join(cells) + ' |')
