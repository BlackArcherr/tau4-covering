#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

cache=yes
replay=no
for arg in "$@"; do
  case "$arg" in
    --cached) cache=no ;;
    --paranoid) replay=yes ;;
    *) echo "usage: scripts/verify.sh [--cached] [--paranoid]" >&2; exit 2 ;;
  esac
done
if [[ $cache == yes ]]; then
  mapfile -t modules < <(awk '/^(public )?import Mathlib\./ {print $NF}' Tau4Covering/*.lean | sort -u)
  lake exe cache get "${modules[@]}"
fi
lake build
for suffix in '' -supplement -paper; do
  lake env lean "scripts/inspect$suffix.lean" > ".lake/build/statement$suffix.txt" ||
    { cat ".lake/build/statement$suffix.txt"; exit 1; }
done
python3 scripts/audit.py
if [[ $replay == yes ]]; then
  for group in proofs paper supplement; do
    "scripts/export-$group.sh"
    lake check --paranoid --from-export=".lake/build/tau4-$group.ndjson"
  done
fi
