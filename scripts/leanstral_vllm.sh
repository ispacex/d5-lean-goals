#!/usr/bin/env bash
# Leanstral 1.5 on d5-lean-goals, on one machine with 4 GPUs (>= 80 GB each), e.g. 4xH100.
# Leanstral is no longer served by the Mistral API (retired 2026-09-30); this uses the open weights.
#   scripts/leanstral_vllm.sh            # serve, set up the checker, run all 35 goals, 8 answers each
# NOT RUN YET (no GPUs so far): the vLLM flags and sampling (temperature 1.0, reasoning_effort high, 32k
# tokens) are the model card's, untested here.
# Env: MODEL (default mistralai/Leanstral-1.5-119B-A6B), TP (4), PORT (8000), JOBS (lean checks at a time, 8).
set -euo pipefail
cd "$(dirname "$0")/.."
MODEL=${MODEL:-mistralai/Leanstral-1.5-119B-A6B}
TP=${TP:-4}; PORT=${PORT:-8000}; JOBS=${JOBS:-8}
LABEL=${LABEL:-leanstral-1.5}

command -v vllm >/dev/null || pip install 'vllm>=0.24'
command -v elan >/dev/null || { curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none; }
export PATH=$HOME/.elan/bin:$PATH

# 1. the model server, flags as on the model card (vllm >= 0.24)
vllm serve "$MODEL" --tensor-parallel-size "$TP" --port "$PORT" --max-model-len 200000 \
  --attention-backend FLASH_ATTN_MLA --reasoning-parser mistral > vllm.log 2>&1 &
# 2. meanwhile, the checker: group-dimension at the pinned commit, Mathlib oleans from the cache
harness/setup_gd.sh ./gd
until curl -sf "http://localhost:$PORT/v1/models" >/dev/null; do sleep 10; done

# 3. the benchmark (resumable: rerun the script and finished goals are skipped)
python3 harness/run.py --provider openai --base-url "http://localhost:$PORT/v1" --model "$MODEL" \
  --label "$LABEL" --max-tokens 32000 --temperature 1.0 --reasoning-effort high --parallel 8 \
  --checker local --gd ./gd --check-jobs "$JOBS" --out "results/$LABEL.jsonl"
python3 tools/summarize.py --goals
