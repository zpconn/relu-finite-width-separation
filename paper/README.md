# Manuscript

**Moving ReLU Gates Break the O(1/m) Finite-Width Bias Law: A Machine-Checked Separation**

Zach Conn

[PDF with proof attachment](paper.pdf) · [Read on GitHub](paper-reader.md) · [Offline HTML](paper.html) · [Bibliography](references.bib) · [Citation metadata](../CITATION.cff)

## Read the paper

The 34-page preprint places the main text (Sections 1–6) and its three figures on pages 1–22, the references on pages 23–24, and the numerical methods and statement audit (with the Mathlib-only formalization certificate) on pages 25–34.

The [opening chapter](manuscript.md) introduces the problem, gives the formal setup (Definitions 2.1–2.3), states Theorems 1–3, and establishes the population NTK benchmark (Proposition 3.1, Corollary 3.2). The [smooth and frozen argument](smooth-proof.md) proves Theorem 1 through Lemmas 4.1–4.2 and Propositions 4.3–4.5. The [moving-gate argument](relu-proof.md) proves Theorems 2 and 3 through Lemmas 5.1–5.3 and Propositions 5.4–5.7. The [empirical study](empirical-study.md) compares those predictions with trained networks. The appendices give the [numerical methods](numerical-appendix.md) and a [declaration-by-declaration statement audit](statement-audit.md).

The PDF, GitHub reader and HTML edition use those same six chapters and the same BibTeX database. The [reference notes](references-check.md) identify the claim supported by each citation and its primary source. The HTML embeds its figures and mathematical rendering for reading from disk. Its source and data links resolve in a checkout.

## Use the standalone sources

The [typesetting archive](paper-sources.zip) contains the complete LaTeX article, three figures, an arXiv compiler manifest, submission metadata and the reproducibility supplement. Extracting it supports an offline build with pdfLaTeX and the AMS article class. The [standalone build instructions](SOURCE-README.md) give the exact commands. The [metadata file](arxiv-metadata.txt) supplies the author, title and abstract.

Open the PDF attachment named `proof-sources.zip`, or take the same [supplement](proof-sources.zip) directly from the repository. Its `REPLAY.md` describes the pinned predecessor and the Lean kernel checks. The supplement also includes the archived inputs for the three figures and the largest-width calibration tapes. The figures can be regenerated from the extracted supplement with `python3 paper/figures.py --check`. The [proof guide](../docs/proof-guide.md) explains how the paper's physical width, signed shortfall and endpoint quantifiers appear in Lean.

## Rebuild the editions

From the repository root, use Python 3.11 or later, Pandoc 3.10.2, pdfLaTeX with AMS-LaTeX, and pypdf 6.16.2. The reference print build uses pdfTeX 1.40.29 (TeX Live 2026). The full build reads the pinned predecessor checkout at commit `5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895`; set `CIRCLE_PREDECESSOR` if it is outside the shared workspace layout. [Checkout instructions](../experiments/REPRODUCE.md#obtain-the-release-and-predecessor)

```sh
python3 paper/build.py
stage=$(mktemp -d)
python3 paper/build_pdf.py --build-dir "$stage"
python3 paper/check_arxiv.py --pack --stage "$stage" --reference paper/paper.pdf
```

The last command compiles the archive in a fresh directory with shell escape disabled, compares the PDF with the release build, and reads back the embedded supplement. The archived TeX includes its formatted bibliography. Readers can typeset it without Pandoc, the Git repository or a network connection.

## Check a download

| Artifact | Release SHA-256 |
|---|---|
| PDF | `67eed6c1be3cda6afce9b216a5d30a1b5e8458a419b91ced119d82ba1cbc0ff4` |
| Standalone typesetting archive | `e985535168a8b67e0792d12bd399a2a4c88afedd9dcbea5a96be94b16f7c0f1a` |
| Embedded proof and figure supplement | `5dc3d018d56bbfca89ad6b52e6982be32b5776bc46df4392ceae0603cef062e0` |

```sh
python3 paper/build.py --check
python3 paper/proof_attachment.py --verify paper/proof-sources.zip
python3 paper/check_arxiv.py paper/paper-sources.zip --reference paper/paper.pdf
```

To verify an independently processed PDF, pass its path to `--preview` in place of `--reference`. The package checker compares the attached ZIP with the typesetting archive. [Compiler manifest](00README.json) · [arXiv compiler specification](https://info.arxiv.org/help/00README.html)

The figure generator reads the archived experimental estimates and checks the supplied interval data. With Matplotlib 3.10.8, NumPy 2.4.4 and Pillow 13.0.0, these commands regenerate the three PNGs and compare them byte for byte.

```sh
python3 paper/figures.py
python3 paper/figures.py --check
```

The [experiment guide](../experiments/README.md) covers the original solver runs, the frozen numerical archives and the independent three-node calibration.
