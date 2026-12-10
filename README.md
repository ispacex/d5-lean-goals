# d5-lean-goals

A small, reproducible benchmark of **Lean 4 goals from research-level group theory**. Each goal is a lemma
that is already proved in [ispacex/group-dimension](https://github.com/ispacex/group-dimension), the Lean
formalization behind the [D₅ project](https://ispacex.github.io/d5) (dimension subgroups of finite
p-groups). The goal file is the lemma's own source file cut right after its statement, with the proof
replaced by `sorry`. A prover has to supply the proof; a full Lean compile with `#print axioms` decides.

- **35 goals**: 10 easy, 14 medium, 9 hard, 2 research-size (see [`goals.json`](goals.json) and
  [the table below](#goals)).
- The three lemmas of the November 2026 Leanstral test (K3, `v_exact`, `w_exact`; tracker MATH-448) are
  included as `g33`–`g35`, for comparison.
- Pinned: group-dimension commit `9ec3a96cf5d9190182c937261aac26ea19e5c15a`, Lean `v4.35.0`, Mathlib `v4.35.0`
  (`56a005855ea17e0b0958f73ec801ae140b0a1679`), as in group-dimension's `lean-toolchain` and
  `lake-manifest.json`.
- Every goal is checked to elaborate with `sorry`, and every reference proof (the original one, in
  [`reference/`](reference)) is checked to be accepted by the same checker.

## Results

RESULTS_PLACEHOLDER

## How a goal is scored

1. The model gets the goal file (imports, everything above the lemma in its source file, the statement) and
   answers with one Lean block: `theorem <name>` with a proof, optionally preceded by auxiliary lemmas.
2. The candidate is built from **our** text: file prefix + the model's *new* auxiliary `theorem`/`lemma`
   declarations + the goal's statement exactly as in the source + the model's proof (the text after its
   `:=`). Whatever header the model writes is dropped, so the statement cannot be changed. Anything else the
   model repeats (the rest of the file, `namespace`, `variable`, `open` lines) is dropped, never compiled.
3. Static rejection of the compiled part: `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`,
   `extern`, `unsafe`, `instance`, `attribute`, `variable`/`include`/`omit`, notation/macro/syntax/elab,
   `namespace`/`section`/`end`, top-level `open`, `#eval`/`run_cmd`, `set_option` other than
   `maxHeartbeats`/`maxRecDepth`.
4. Compile: `lake env lean` in the pinned group-dimension checkout, with `#print axioms <name>` appended.
   Accepted iff Lean exits 0, no error, no `sorry` warning, and the axioms are within
   `propext`, `Classical.choice`, `Quot.sound`.
5. On failure the compiler output (errors, truncated to 6 KB) goes back to the model; up to **8 answers per
   goal** (as in MATH-448). The conversation keeps the task, the last answer and its errors.

A record per attempt is appended to `results/<model>.jsonl`: goal, tier, model, attempt, success, reason
(`compile_error`, `forbidden`, `no_code`, `no_target`, `timeout`, `api_error`, ...), tokens, model and
check seconds, axioms. Full conversations are in `results/<model>.transcripts/`.

## Reproduce

Requirements: Linux or macOS, `git`, `curl`, [`elan`](https://github.com/leanprover/elan), Python ≥ 3.10
(stdlib only), ~8 GB RAM per parallel check, ~6 GB disk.

```bash
git clone https://github.com/ispacex/d5-lean-goals && cd d5-lean-goals
harness/setup_gd.sh ./gd            # clone group-dimension @ pinned commit, Mathlib cache, build the imports
harness/check.py --gd ./gd --mode goal -j 4         # 35/35: every goal elaborates with sorry
harness/check.py --gd ./gd --mode reference -j 4    # 35/35: every original proof is accepted
```

Run a model (any OpenAI-compatible endpoint):

```bash
harness/run.py --provider openai --base-url https://api.mistral.ai/v1 --model magistral-medium-latest \
    --api-key-file ~/.config/mistral/api-key --checker local --gd ./gd \
    --out results/magistral-medium-latest.jsonl
python3 tools/summarize.py --goals
```

`--checker tm` sends each round of answers to a [tm](https://task.math.tmless.org) job on our runner
(kimmy); it is how the runs below were checked and needs our infrastructure. `--provider omos` drives a
chat in [Open Math OS](https://os.openmathmodel.org) (Platform API; the platform's agent answers).

### Leanstral on your own GPUs (vLLM)

Leanstral is no longer served by the Mistral API (retired 30.09.2026); the open weights are on Hugging
Face. On a machine with 4 GPUs (≥ 80 GB each):

```bash
pip install 'vllm>=0.24'
vllm serve mistralai/Leanstral-1.5-119B-A6B --tensor-parallel-size 4 --max-model-len 200000 \
    --attention-backend FLASH_ATTN_MLA --reasoning-parser mistral &
harness/setup_gd.sh ./gd
harness/run.py --provider openai --base-url http://localhost:8000/v1 \
    --model mistralai/Leanstral-1.5-119B-A6B --label leanstral-1.5 --max-tokens 32000 \
    --temperature 1.0 --reasoning-effort high \
    --checker local --gd ./gd --check-jobs 8 --parallel 8 --out results/leanstral-1.5.jsonl
```

(`scripts/leanstral_vllm.sh` does exactly this. **Not run yet**: we have no GPUs for it so far, so the vLLM
flags and sampling — temperature 1.0, `reasoning_effort` high, 32k tokens — are the model card's, untested
here.) The run resumes: goals already solved or exhausted in
`--out` are skipped.

## Goals

GOALS_PLACEHOLDER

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
  errors. Agent setups (lean-lsp-mcp, repository access) are a different, stronger regime.

License: MIT, as group-dimension (the goal and reference files are excerpts of it).
