# Building the standalone paper

Extract the entire source ZIP into an empty directory. It contains the
self-contained `paper.tex`, the three figures used in the paper, and
`proof-sources.zip`. The bibliography is typeset in `paper.tex`.
The build uses pdfLaTeX with the standard AMS article class and three passes.
From the extracted directory, run

```sh
sha256sum -c SHA256SUMS
export SOURCE_DATE_EPOCH=1783814400 FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
```

The production environment uses pdfTeX 1.40.29 (TeX Live 2026). The PDF
includes one attachment named `proof-sources.zip`. A second copy appears
beside `paper.tex` so the document can be typeset offline. To inspect the
proof inputs, extract this ZIP into its own directory, run
`python3 check_proof.py --verify .` there, and follow its `REPLAY.md` for
the two independent Lean kernel checks. Source hashes are in `SHA256SUMS`
inside each archive. The proof attachment also contains the plotting script,
its ten published CSV inputs, the three raw high-width calibration cohorts,
and the numerical sensitivity tables. In the extracted attachment, run
`python3 paper/figures.py --check` using the versions in `REPLAY.md` to
regenerate and compare all three figures.

The repository command `python3 paper/check_arxiv.py --reference paper/paper.pdf`
recompiles the standalone source archive in an isolated directory and checks
the result against the release PDF. The optional `--preview FILE` checks the
archived proof attachment in an independently supplied PDF.
