PYTHON ?= python3

all: editions supplement pdf archive

editions:
	$(PYTHON) build.py

supplement:
	$(PYTHON) proof_attachment.py

pdf: supplement
	$(PYTHON) build_pdf.py --output paper.pdf

archive: supplement
	@stage=$$(mktemp -d); \
	trap 'rm -rf "$$stage"' EXIT; \
	$(PYTHON) build_pdf.py --build-dir "$$stage" --output paper.pdf; \
	$(PYTHON) check_arxiv.py --pack --stage "$$stage" --reference paper.pdf

verify:
	$(PYTHON) build.py --check
	$(PYTHON) proof_attachment.py --verify proof-sources.zip
	$(PYTHON) check_arxiv.py paper-sources.zip --reference paper.pdf

clean:
	rm -f paper.aux paper.log paper.out paper.toc paper.fls paper.fdb_latexmk

.PHONY: all editions supplement pdf archive verify clean
