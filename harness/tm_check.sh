#!/usr/bin/env bash
# tm_check.sh MODE [DIR] — run on a tm runner (kimmy, cache "mikh"): make sure the pinned group-dimension is
# built in $JOB_CACHE (once; later jobs reuse it), then check. Results go to $JOB_OUT/results-MODE.json.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
mode=$1; dir=${2:-}
export PATH=$HOME/.elan/bin:$PATH
rev=$(python3 -c "import json;print(json.load(open('$here/goals.json'))['group_dimension_rev'])")
gd=$JOB_CACHE/d5-lean-goals/gd-$rev
mkdir -p "$(dirname "$gd")"
(
  flock 9
  bash "$here/harness/setup_gd.sh" "$gd"
) 9>"$gd.lock"
args=(--gd "$gd" --mode "$mode" -j "${D5LG_J:-4}" --out "$JOB_OUT/results-$mode.json")
[ -n "$dir" ] && args+=(--dir "$here/$dir")
python3 "$here/harness/check.py" "${args[@]}"
