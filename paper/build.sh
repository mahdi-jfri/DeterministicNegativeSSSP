#!/bin/sh
# Build the corrected copy of the paper: runs pdflatex in build/ (the bibliography is main.bbl,
# from the paper's source), reports errors, undefined references and multiply defined labels, and
# copies the PDF to deterministic-negative-sssp-corrected.pdf.
cd "$(dirname "$0")" || exit 1
mkdir -p build
cp main.bbl build/
# With LaTeX 2026, cleveref and hyperref, each theorem type that shares the counter of
# `theorem` (header.tex) raises "Command \c@<name> already defined" when it is declared, and
# LaTeX goes on with the shared counter, so the numbering is the paper's. These are the only
# errors that the check below allows.
run() { pdflatex -interaction=nonstopmode -output-directory=build main.tex > build/stdout.txt 2>&1; }
run; run; run
ok=1
if grep -n '^!' build/main.log | grep -v 'LaTeX Error: Command \\c@[a-z]* already defined'; then ok=0; fi
if grep -n -E 'Reference .* undefined|There were undefined references' build/main.log; then ok=0; fi
if grep -n -E 'multiply defined' build/main.log; then ok=0; fi
if grep -n 'FIXKIND MISSING' build/main.log; then ok=0; fi
[ -f build/main.pdf ] || ok=0
if [ $ok -eq 0 ]; then echo "errors, see build/main.log"; exit 1; fi
cp build/main.pdf deterministic-negative-sssp-corrected.pdf
echo "deterministic-negative-sssp-corrected.pdf: $(pdfinfo deterministic-negative-sssp-corrected.pdf 2>/dev/null | sed -n 's/^Pages: *//p') pages"
