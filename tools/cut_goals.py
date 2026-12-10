#!/usr/bin/env python3
"""Cut the benchmark goals out of a group-dimension checkout.

usage: tools/cut_goals.py <group-dimension checkout> [<rev>]

For every line of tools/goals_spec.tsv this writes
  goals/<id>.lean      the source file up to the declaration, then its statement with the proof `sorry`
  reference/<id>.lean  the same prefix with the original proof (the reference solution)
and goals.json with the metadata the harness needs (the exact statement text the answer must keep).
"""
import json, os, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "harness"))
from leanscan import declarations

here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
gd = sys.argv[1]
rev = sys.argv[2] if len(sys.argv) > 2 else subprocess.check_output(
    ['git', '-C', gd, 'rev-parse', 'HEAD'], text=True).strip()

os.makedirs(os.path.join(here, 'goals'), exist_ok=True)
os.makedirs(os.path.join(here, 'reference'), exist_ok=True)
meta = []
for line in open(os.path.join(here, 'tools', 'goals_spec.tsv')):
    if line.startswith('#') or not line.strip():
        continue
    gid, src, name, tier = line.rstrip('\n').split('\t')
    text = open(os.path.join(gd, src)).read()
    ds = [d for d in declarations(text) if d['name'] == name]
    if len(ds) != 1:
        sys.exit(f'{gid}: {len(ds)} declarations named {name} in {src}')
    d = ds[0]
    prefix = text[:d['start']]
    head = text[d['start']:d['assign']].rstrip()      # docstring, attributes, `theorem name ... : type`
    proof = text[d['assign']:d['end']]                 # `:= ...` as in the source
    goal = prefix + head + ' := by\n  sorry\n'
    ref = prefix + head + ' ' + proof + '\n'
    open(os.path.join(here, 'goals', gid + '.lean'), 'w').write(goal)
    open(os.path.join(here, 'reference', gid + '.lean'), 'w').write(ref)
    meta.append(dict(
        id=gid, tier=tier, name=name, source=src, line=d['kw_line'],
        url=f'https://github.com/ispacex/group-dimension/blob/{rev}/{src}#L{d["kw_line"]}',
        header=head, prefix_lines=prefix.count('\n'), prefix_chars=len(prefix),
        reference_proof_lines=proof.count('\n') + 1))
json.dump(dict(group_dimension_rev=rev, goals=meta), open(os.path.join(here, 'goals.json'), 'w'),
          indent=1, ensure_ascii=False)
print(len(meta), 'goals')
