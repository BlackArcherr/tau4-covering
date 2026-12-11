#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error main.tex > /dev/null ||
    { tail -n 40 main.log; exit 1; }
done
if grep -E 'LaTeX Warning|Package .* Warning|Overfull|undefined references' main.log; then exit 1; fi
grep 'Output written on' main.log
