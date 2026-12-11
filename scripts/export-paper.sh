#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
lake build Tau4Appendices
proofs=.lake/build/tau4-paper.ndjson
temporary=$(mktemp "${proofs}.XXXXXX")
trap 'rm -f -- "$temporary"' EXIT
mapfile -t roots < <(awk '/^#print axioms / {print $3}' scripts/inspect-paper.lean)
lake env leanexport Tau4Appendices -- "${roots[@]}" > "$temporary"
mv -- "$temporary" "$proofs"
