#!/usr/bin/env bash
set -euo pipefail
manuscript_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
run_tex() {
  if [[ -n "${TEX_WRAPPER:-}" ]]; then
    "$TEX_WRAPPER" "$@"
  else
    "$@"
  fi
}
mkdir -p "$manuscript_dir/build" "$manuscript_dir/pdfs" "$manuscript_dir/supplement/build"
cd "$manuscript_dir/supplement/tex"
run_tex latexmk -pdf -g -interaction=nonstopmode -halt-on-error -outdir=../build supplement.tex
cp ../build/supplement.pdf ../supplement.pdf
cd "$manuscript_dir/tex"
run_tex latexmk -pdf -g -interaction=nonstopmode -halt-on-error -outdir=../build main.tex
cp ../build/main.pdf ../pdfs/main.pdf
printf '%s\n' 'Built Manuscript/pdfs/main.pdf and Manuscript/supplement/supplement.pdf.'
