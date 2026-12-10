# d5-lean-goals

A small, reproducible benchmark of **Lean 4 goals from research-level group theory**. Each goal is a lemma
that is already proved in [ispacex/group-dimension](https://github.com/ispacex/group-dimension), the Lean
formalization behind the [D₅ project](https://ispacex.github.io/d5) (dimension subgroups of finite
p-groups). The goal file is the lemma's own source file cut right after its statement, with the proof
replaced by `sorry`. A prover has to supply the proof; a full Lean compile with `#print axioms` decides.

- **35 goals**: 10 easy, 14 medium, 9 hard, 2 research-size (see [`goals.json`](goals.json) and
  [the table below](#goals)).
- The three lemmas of the November 2026 Leanstral test (K3, `v_exact`, `w_exact`) are
  included as `g33`–`g35`, for comparison.
- Pinned: group-dimension commit `9ec3a96cf5d9190182c937261aac26ea19e5c15a`, Lean `v4.35.0`, Mathlib `v4.35.0`
  (`56a005855ea17e0b0958f73ec801ae140b0a1679`), as in group-dimension's `lean-toolchain` and
  `lake-manifest.json`.
- Every goal is checked to elaborate with `sorry`, and every reference proof (the original one, in
  [`reference/`](reference)) is checked to be accepted by the same checker.

## Results

First runs, 10 December 2026. Every success below was re-checked with the final checker
([`checks/recheck-accepted.json`](checks/recheck-accepted.json): 10/10 re-accepted, same type as the goal,
standard axioms only).

| model | solved | easy (10) | medium (14) | hard (9) | research (2) | answers | answers per goal (max) | prompt tok | completion tok | API failures |
|---|---|---|---|---|---|---|---|---|---|---|
| magistral-medium-latest | **7/35** | 4 | 3 | 0 | 0 | 129 | 5 | 0.61 M | 2.21 M | 113 |
| magistral-small-latest | **3/35** | 2 | 1 | 0 | 0 | 199 | 6 | 1.49 M | 1.64 M | 66 |

| model | status |
|---|---|
| Leanstral 1.5 (`mistralai/Leanstral-1.5-119B-A6B`) | **pending (GPU)**: no longer on the Mistral API; ready to run on 4 GPUs with `scripts/leanstral_vllm.sh` |
| Kimi K3.1 Pro, GLM 5.3, Mistral Large 4 (Open Math OS) | **not run yet**: the platform's VM was saturated by background runs its chat agent started (see notes); harness ready (`--provider omos`) |
| Claude | not run (no API budget for it here) |

Settings: Mistral API, `reasoning_effort: high` (without it Magistral answers with no reasoning at all),
`max_tokens` 40000, default temperature; checks on our runner (`--checker tm`).

**Both Magistral runs are incomplete, and the table counts only what happened.** The Mistral account hit
its spending cap (HTTP 402 "API budget exhausted") during round 5 (medium) and round 7 (small), so
magistral-medium-latest got 2–5 answers per goal and magistral-small-latest 5–6, not 8. Also, 15 requests
were lost to a harness bug, fixed since: after an answer with an empty text part (all tokens spent on
reasoning), the next request was refused (HTTP 400). Failed requests are listed as "API failures" and are
not counted as answers. Cost at list prices ($2/$5 and $0.5/$1.5 per M tokens): about $12.3 and $3.2.

What the failures look like (reasons per answer): magistral-medium — 103 compile errors, 15 answers without a
Lean block, 4 rejected by the static rules (`sorry`); magistral-small — 187 compile errors, 7 rejected
(`sorry`), 2 without a Lean block. By the first error of each rejected compile kept in the transcripts (237): unsolved goals 63, type
mismatch 36, parse errors 25, failed rewrites 19, unknown identifiers 17, other 77.

Per goal:

| goal | tier | magistral-medium-latest | magistral-small-latest |
|---|---|---|---|
| g01 `D_le_of_D_quotient_eq_bot` | easy | ✘ 5 | ✘ 6 |
| g02 `D_two` | easy | ✘ 4 | ✘ 6 |
| g03 `eq_one_or_eq_of_mem_zpowers` | easy | ✘ 5 | ✘ 6 |
| g04 `two_pow_dvd_choose` | easy | ✘ 5 | ✔ 2 |
| g05 `six_mul_choose_three` | easy | ✘ 5 | ✘ 6 |
| g06 `choose_three_cast` | easy | ✔ 1 | ✘ 6 |
| g07 `commutator_mul_central` | easy | ✔ 5 | ✘ 6 |
| g08 `tc_pow_right` | easy | ✔ 1 | ✔ 4 |
| g09 `commutator_mem_D` | easy | ✘ 5 | ✘ 6 |
| g10 `CommGroup.finite_of_pow` | easy | ✔ 4 | ✘ 6 |
| g11 `lowerCentralSeries_le_map_of_surjective` | medium | ✘ 5 | ✘ 6 |
| g12 `D_two_le_commutator` | medium | ✘ 4 | ✘ 6 |
| g13 `mapDomain_mem_augIdeal_pow` | medium | ✘ 5 | ✘ 6 |
| g14 `conj_pow_eq_of_commute` | medium | ✔ 4 | ✘ 6 |
| g15 `mem_closure_pair_of_commute` | medium | ✘ 5 | ✘ 6 |
| g16 `pow_central` | medium | ✔ 2 | ✘ 6 |
| g17 `lazard_normal` | medium | ✘ 4 | ✘ 6 |
| g18 `mul_pow_formula` | medium | ✘ 4 | ✘ 6 |
| g19 `tc_pow_three_right` | medium | ✘ 4 | ✘ 6 |
| g20 `tc_pow_nine` | medium | ✘ 4 | ✘ 6 |
| g21 `tc_pow_right_L2` | medium | ✘ 4 | ✘ 6 |
| g22 `mul_mem_Ik_add` | medium | ✔ 1 | ✔ 3 |
| g23 `commutatorElement_mem_of_gen` | medium | ✘ 4 | ✘ 6 |
| g24 `three_dvd_choose3` | medium | ✘ 4 | ✘ 6 |
| g25 `commutator_lcs_le` | hard | ✘ 4 | ✘ 6 |
| g26 `pc_jacobi` | hard | ✘ 4 | ✘ 6 |
| g27 `comm_mem_zpowers_of_class_two` | hard | ✘ 3 | ✘ 6 |
| g28 `tc_pow_formula` | hard | ✘ 3 | ✘ 6 |
| g29 `isCyclic_of_unique_subgroup_prime` | hard | ✘ 3 | ✘ 6 |
| g30 `eq_bot_of_eq_commutator_sup_pow` | hard | ✘ 2 | ✘ 5 |
| g31 `pow_p_gamma4` | hard | ✘ 3 | ✘ 5 |
| g32 `lemma7` | hard | ✘ 3 | ✘ 6 |
| g33 `tc_pow_right_K3` | hard | ✘ 4 | ✘ 6 |
| g34 `v_exact` | research | ✘ 3 | ✘ 6 |
| g35 `w_exact` | research | ✘ 3 | ✘ 6 |

✔ k: accepted at the k-th answer; ✘ n: n answers, none accepted.


## How a goal is scored

1. The model gets the goal file (imports, everything above the lemma in its source file, the statement) and
   answers with one Lean block: `theorem <name>` with a proof, optionally preceded by auxiliary lemmas.
2. The candidate is built from **our** text: file prefix + the model's *new* auxiliary `theorem`/`lemma`
   declarations + the goal's statement exactly as in the source + the model's proof (the text after its
   `:=`, up to the next top-level line). The header the model writes is dropped. Everything else the model
   writes (repeats of the file, `def`s, `namespace`, `variable`, `open` lines, trailing commands) is
   dropped, never compiled; note that auxiliary `def`s are therefore not supported.
3. Static rejection: each compiled piece (every auxiliary lemma, the proof) must close all its comments and
   strings and must not contain, anywhere outside comments/strings: `sorry`/`sorryAx`, `admit`, `axiom`,
   native evaluation (`native_decide`, `decide +native`, `native := …`, `ofReduceBool`, `implemented_by`,
   `extern`, `unsafe`, `opaque`), `instance`, `attribute`, attributes other than `@[simp]`,
   `variable`/`include`/`omit`, `local`/`scoped`, notation/macro/syntax/elab/`export`,
   `namespace`/`section`/`end`/`universe`/`mutual`, any `#`-command, `run_cmd`/`run_tac`, raw strings,
   `set_option` other than `maxHeartbeats`/`maxRecDepth`/`synthInstance.maxHeartbeats`; auxiliary lemmas may
   not use `open`. The dangerous part of this list (`sorry`, `admit`, `axiom`, native/unsafe code,
   notation/macro/syntax/elab, `#`-commands, meta-programming, attributes, `set_option`) is also checked on
   the **raw** text, comments and strings included, and `«…»` identifiers and interpolated strings (`s!"…"`)
   are rejected: so no disagreement between our comment/string scanner and Lean's lexer can hide them. An
   honest answer that merely mentions `sorry` in a comment is rejected too; that is the price.
   The fixed statement must still be read back as the one declaration of the name where we placed it.
4. Compile: `lake env lean --json` in the pinned group-dimension checkout, with
   `#print axioms <name>` and `set_option pp.all true in #check @<name>` appended. Accepted iff Lean exits 0,
   there is no error and no `sorry` warning, the axioms report **on our appended line** lists nothing beyond
   `propext`, `Classical.choice`, `Quot.sound`, no other message looks like an axioms report, and the
   target's full name and `pp.all` type equal those of the goal file
   ([`checks/goal_types.json`](checks/goal_types.json)).
5. On failure the compiler output (errors, truncated to 6 KB) goes back to the model; up to **8 answers per
   goal**, as in the November 2026 test. The conversation keeps the task, the last answer and its errors.
   An API failure does not use up an answer (up to 3 per goal).

Controls ([`tests/`](tests), wiki-703 style): `tests/test_static.py` feeds 22 crafted cheating answers to
the static rules (all rejected) and checks that all 35 reference proofs pass them;
`tests/make_controls.py` writes 11 candidate files that bypass the static rules, 8 cheats (sorry, a wrong proof,
`native_decide`, a new axiom, a changed statement, a statement hidden in a comment, a spoofed axioms
message, `#guard_msgs`) and 3 genuine proofs. The checker rejects all 8 negatives and accepts the 3
positives ([`checks/controls.json`](checks/controls.json), tm job 20261210-032945-d5lg-controls2); the spoof
control is a genuine proof plus a forged report, so only the spoof detector can reject it.

Limit: step 4 elaborates the candidate file itself, so a candidate that redefines `#print axioms` or
`#check` (with `macro_rules`, `elab_rules`, …) could forge the appended reports; only step 3 stops that,
which is why its meta-command rules work on the raw text. A checker that reads the compiled environment in
a separate process (lean4checker-style) would not depend on that; it is not done here.

Each run appends one record per attempt to its `--out` file (here `results/<model>.jsonl`): goal, tier,
model, attempt, success, reason (`compile_error`, `forbidden`, `no_code`, `no_target`, `timeout`,
`statement_changed`, ...), tokens, model and check seconds, axioms. Conversations are in
`results/<model>.transcripts/`.

## Reproduce

Requirements: Linux or macOS, `git`, `curl`, [`elan`](https://github.com/leanprover/elan), Python ≥ 3.10
(stdlib only), ~8 GB RAM per parallel check, ~6 GB disk.

```bash
git clone https://github.com/ispacex/d5-lean-goals && cd d5-lean-goals
harness/setup_gd.sh ./gd            # clone group-dimension @ pinned commit, Mathlib cache, build the imports
python3 harness/check.py --gd ./gd --mode goal -j 4 --out /tmp/goal.json   # 35/35 elaborate with sorry
python3 harness/check.py --gd ./gd --mode reference -j 4   # 35/35 original proofs accepted
python3 tests/test_static.py
python3 tests/make_controls.py && python3 harness/check.py --gd ./gd --mode candidates \
    --dir tests/controls --out /tmp/c.json && python3 tests/make_controls.py --verify /tmp/c.json
```

Run a model (any OpenAI-compatible endpoint):

```bash
python3 harness/run.py --provider openai --base-url https://api.mistral.ai/v1 \
    --model magistral-medium-latest --reasoning-effort high --max-tokens 40000 --api-key-file ~/.config/mistral/api-key --checker local --gd ./gd \
    --out results/magistral-medium-latest.jsonl
python3 tools/summarize.py --goals
```

`--checker tm` sends each round of answers to a [tm](https://task.math.tmless.org) job on our runner
(kimmy); it is how the runs below were checked and needs our infrastructure. `--provider omos` drives a
chat in [Open Math OS](https://os.openmathmodel.org) (Platform API). There the platform's chat agent
answers; it is told not to use tools, but it runs in a VM with tools and this is not enforced: each record
counts the agent's non-model records in `tool_records`.

### Leanstral on your own GPUs (vLLM)

Leanstral is no longer served by the Mistral API (the docs list it as retired; it answered on our key in
November 2026, not in December); the open weights are on Hugging
Face. On a machine with 4 GPUs (≥ 80 GB each):

```bash
pip install 'vllm>=0.24'
vllm serve mistralai/Leanstral-1.5-119B-A6B --tensor-parallel-size 4 --max-model-len 200000 \
    --attention-backend FLASH_ATTN_MLA --reasoning-parser mistral &
harness/setup_gd.sh ./gd
python3 harness/run.py --provider openai --base-url http://localhost:8000/v1 \
    --model mistralai/Leanstral-1.5-119B-A6B --label leanstral-1.5 --max-tokens 32000 \
    --temperature 1.0 --reasoning-effort high \
    --checker local --gd ./gd --check-jobs 8 --parallel 8 --out results/leanstral-1.5.jsonl
```

(`scripts/leanstral_vllm.sh` does exactly this. **Not run yet**: we have no GPUs for it so far, so the vLLM
flags and sampling — temperature 1.0, `reasoning_effort` high, 32k tokens — are the model card's, untested
here.) The run resumes: goals already solved or exhausted in
`--out` are skipped.

## Goals

| id | tier | declaration | source | context lines | reference proof lines |
|---|---|---|---|---|---|
| g01 | easy | `D_le_of_D_quotient_eq_bot` | [Reduction.lean:48](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Reduction.lean#L48) | 46 | 5 |
| g02 | easy | `D_two` | [DTwo.lean:107](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/DTwo.lean#L107) | 103 | 5 |
| g03 | easy | `eq_one_or_eq_of_mem_zpowers` | [Candidate.lean:306](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Candidate.lean#L306) | 305 | 4 |
| g04 | easy | `two_pow_dvd_choose` | [Kernel/Carrier.lean:145](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Kernel/Carrier.lean#L145) | 143 | 4 |
| g05 | easy | `six_mul_choose_three` | [Kernel/Decomposition.lean:530](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Kernel/Decomposition.lean#L530) | 529 | 5 |
| g06 | easy | `choose_three_cast` | [Nonterminal.lean:366](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Nonterminal.lean#L366) | 365 | 6 |
| g07 | easy | `commutator_mul_central` | [Jennings/ClassThree.lean:140](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Jennings/ClassThree.lean#L140) | 138 | 5 |
| g08 | easy | `tc_pow_right` | [Passi.lean:102](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Passi.lean#L102) | 101 | 4 |
| g09 | easy | `commutator_mem_D` | [LowerCentral.lean:61](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/LowerCentral.lean#L61) | 59 | 6 |
| g10 | easy | `CommGroup.finite_of_pow` | [DThree.lean:132](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/DThree.lean#L132) | 131 | 5 |
| g11 | medium | `lowerCentralSeries_le_map_of_surjective` | [Reduction.lean:29](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Reduction.lean#L29) | 26 | 7 |
| g12 | medium | `D_two_le_commutator` | [DTwo.lean:92](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/DTwo.lean#L92) | 90 | 11 |
| g13 | medium | `mapDomain_mem_augIdeal_pow` | [LowerCentral.lean:107](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/LowerCentral.lean#L107) | 106 | 14 |
| g14 | medium | `conj_pow_eq_of_commute` | [Candidate.lean:275](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Candidate.lean#L275) | 274 | 13 |
| g15 | medium | `mem_closure_pair_of_commute` | [ClassFourOrder.lean:184](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/ClassFourOrder.lean#L184) | 183 | 17 |
| g16 | medium | `pow_central` | [DThree.lean:329](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/DThree.lean#L329) | 326 | 9 |
| g17 | medium | `lazard_normal` | [Jennings/Lazard.lean:94](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Jennings/Lazard.lean#L94) | 93 | 14 |
| g18 | medium | `mul_pow_formula` | [Nonterminal.lean:146](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Nonterminal.lean#L146) | 143 | 24 |
| g19 | medium | `tc_pow_three_right` | [ExpThree.lean:253](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/ExpThree.lean#L253) | 250 | 21 |
| g20 | medium | `tc_pow_nine` | [ExpThreePlus.lean:74](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/ExpThreePlus.lean#L74) | 72 | 19 |
| g21 | medium | `tc_pow_right_L2` | [Star/Row.lean:27](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Star/Row.lean#L27) | 25 | 10 |
| g22 | medium | `mul_mem_Ik_add` | [Kernel/Magnus.lean:150](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Kernel/Magnus.lean#L150) | 148 | 15 |
| g23 | medium | `commutatorElement_mem_of_gen` | [Gruenberg.lean:91](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Gruenberg.lean#L91) | 88 | 20 |
| g24 | medium | `three_dvd_choose3` | [G4Cube.lean:139](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/G4Cube.lean#L139) | 137 | 14 |
| g25 | hard | `commutator_lcs_le` | [ClassFour.lean:54](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/ClassFour.lean#L54) | 52 | 27 |
| g26 | hard | `pc_jacobi` | [Nonterminal.lean:199](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Nonterminal.lean#L199) | 196 | 27 |
| g27 | hard | `comm_mem_zpowers_of_class_two` | [ClassFourOrder.lean:206](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/ClassFourOrder.lean#L206) | 204 | 46 |
| g28 | hard | `tc_pow_formula` | [G4Cube.lean:54](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/G4Cube.lean#L54) | 52 | 43 |
| g29 | hard | `isCyclic_of_unique_subgroup_prime` | [MinimalThree.lean:43](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/MinimalThree.lean#L43) | 40 | 79 |
| g30 | hard | `eq_bot_of_eq_commutator_sup_pow` | [Jennings/Lazard.lean:186](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Jennings/Lazard.lean#L186) | 184 | 59 |
| g31 | hard | `pow_p_gamma4` | [ClassFour.lean:612](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/ClassFour.lean#L612) | 610 | 35 |
| g32 | hard | `lemma7` | [Kernel/Decomposition.lean:417](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Kernel/Decomposition.lean#L417) | 413 | 56 |
| g33 | hard | `tc_pow_right_K3` (K3, Nov 2026 test) | [Star/VWAux.lean:130](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Star/VWAux.lean#L130) | 128 | 33 |
| g34 | research | `v_exact` (Nov 2026 test) | [Star/VW.lean:23](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Star/VW.lean#L23) | 21 | 168 |
| g35 | research | `w_exact` (Nov 2026 test) | [Star/VW.lean:269](https://github.com/ispacex/group-dimension/blob/9ec3a96cf5d9190182c937261aac26ea19e5c15a/GroupDimension/Star/VW.lean#L269) | 267 | 218 |

`tools/cut_goals.py <group-dimension checkout>` regenerates `goals/`, `reference/` and `goals.json` from
[`tools/goals_spec.tsv`](tools/goals_spec.tsv).

## Notes and limits

- The goals come from one project and share its definitions, so this is a test of working inside a
  research code base (reading local definitions, reusing local lemmas), not of Mathlib knowledge alone.
- The file prefix keeps the lemmas proved above the goal *with their proofs*; that is the context a human
  had. Later lemmas of the same file are not visible.
- group-dimension is public, so the reference proofs may be in a model's training data. The repository
  was created in October 2026.
- No retrieval, no tools, no Lean server for the model: it sees only the goal file and the compiler
  errors (for Open Math OS chats, see the caveat above). Agent setups (lean-lsp-mcp, repository access) are a different, stronger regime.

- Open Math OS: our first launch opened 36 chats at once (three models × 12). The VM then reported its
  limit of 32 concurrent "explorations" as full, apparently background runs started by the chat agents
  despite the "no tools" instruction, and its runtime did not support stopping them through the API
  (`chat_stop` failed). The Kimi/GLM/Mistral Large rows wait for that
  VM to be free (restart by the team owner) and are then one command each, e.g.
  `python3 harness/run.py --provider omos --model moonshotai/kimi-k3.1-pro --label kimi-k3.1-pro
  --reasoning-effort max --parallel 8 --checker tm --out results/kimi-k3.1-pro.jsonl`.
- For `g33`–`g35` (K3, `v_exact`, `w_exact`) the November 2026 test had Leanstral 1.5.1 at 0/3 with 8
  answers each, under a different context (file excerpts and a paper proof, 132 KB), and Kimi K3.1 Pro at
  3/3 as an agent with repository access and builds; those numbers are not on this benchmark's terms.
- In `results/magistral-*.jsonl` the `attempt` field of runs before the fix counts API failures too;
  `tools/summarize.py` ignores records with reason `api_error` and numbers answers itself.

License: MIT, as group-dimension (the goal and reference files are excerpts of it).
