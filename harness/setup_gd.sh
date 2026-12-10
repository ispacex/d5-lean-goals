#!/usr/bin/env bash
# setup_gd.sh DIR — clone group-dimension at the benchmark's pinned commit into DIR and build what the goals
# import (Mathlib comes as prebuilt oleans from `lake exe cache get`; nothing of Mathlib is compiled).
# Idempotent: a finished build leaves DIR/.d5lg-built. Needs git, curl and elan (lean toolchains).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
dir=$1
rev=$(python3 -c "import json;print(json.load(open('$here/goals.json'))['group_dimension_rev'])")
if [ -f "$dir/.d5lg-built" ] && [ "$(cat "$dir/.d5lg-built")" = "$rev" ]; then
  echo "group-dimension $rev already built in $dir"; exit 0
fi
if [ ! -d "$dir/.git" ]; then
  git clone -q https://github.com/ispacex/group-dimension "$dir"
fi
git -C "$dir" fetch -q origin
git -C "$dir" checkout -q --detach "$rev"
cd "$dir"
command -v lake >/dev/null || export PATH=$HOME/.elan/bin:$PATH
lake exe cache get
# the modules the goal files import
mods=$(cat "$here"/goals/*.lean | sed -n 's/^\(public \)\{0,1\}import \(GroupDimension[A-Za-z0-9_.]*\).*/\2/p' | sort -u)
echo "building: $mods"
lake build $mods
echo "$rev" > .d5lg-built
