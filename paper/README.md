# Building the paper

The six Markdown files at the repository root are the publication source, in reading order.

1. [Manuscript and theorem statements](../manuscript.md)
2. [Smooth and frozen proof](../smooth-proof.md)
3. [Moving-gate proof](../relu-proof.md)
4. [Empirical study](../empirical-study.md)
5. [Numerical appendix](../numerical-appendix.md)
6. [Statement audit](../statement-audit.md)

Run the following commands from the repository root. The HTML build requires Python 3.10 or later and Pandoc 3. The PDF build also needs Chromium or Chrome Headless Shell and pypdf 6 installed in the Python environment. The PDF command regenerates both editions.

```sh
python3 paper/build.py
python3 paper/build_pdf.py
```

Use `--chromium PATH` or the `CHROMIUM` environment variable to select a browser executable. On an isolated build host that requires the browser's no-sandbox mode, pass `--no-sandbox` explicitly. The production versions of Pandoc and pypdf are 3.10.2 and 6.16.2 respectively. Pagination can change with browser and font versions.

The three figures are generated from the archived CSV results. To regenerate them and check their bytes against the checked-in PNG files, run the following commands in an environment with Matplotlib 3.10.8, NumPy 2.4.4, and Pillow 13.0.0. The check can run on its own and leaves the files untouched.

```sh
python3 paper/figures.py
python3 paper/figures.py --check
```

The [HTML edition](../paper.html) opens directly from disk. It embeds the figures and uses native MathML with the original TeX annotations. Its contents navigation links to chapters and opening sections. The [A4 PDF](../paper.pdf) opens with the paper title and introduction and includes a bookmark outline, selectable text, and a tagged structure. Both editions link to the local Lean sources and archived data. Keep the edition beside the source tree to follow these links. Lean fragments such as `#L42` identify the line in the linked source. The statement audit also prints each Lean filename and line alongside its declaration.

The HTML build checks included chapter titles, duplicate anchors, cross-chapter links, image embedding, local paths, and Lean line ranges. The PDF build checks A4 page dimensions, its outline and tags, the named destinations, and every local link after replacing the build machine's file URLs with repository-relative paths.
