#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
mkdir -p .lake/build
log=.lake/build/nine-replay.log
python3 scripts/certify-nine.py --jobs "${1:-2}" | tee "$log"
directory=$(head -n 1 "$log")
cmp verification/nine/NinePointMaximum.lean "$directory/NinePointMaximum.lean"
cmp verification/nine/axioms.txt "$directory/NinePointMaximum.log"
cat "$directory/NinePointMaximum.log"
lake build Tau4Covering.Article
LEAN_PATH="$directory:$(lake env printenv LEAN_PATH)" lean verification/nine/AppendixA.lean |
  tee .lake/build/appendix-a.txt
cmp verification/nine/appendix-a.txt .lake/build/appendix-a.txt
