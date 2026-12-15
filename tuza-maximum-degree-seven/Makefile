# Makefile for the tuza-delta7 paper repository.
#
#   make check        fast verification subset
#   make check-full   complete verification suite
#   make paper        build paper/main.pdf with plain pdflatex
#   make sha256       (re)generate evidence/SHA256SUMS.txt
#   make clean        remove build products
#
# All checkers are standard-library-only Python 3.10+ and use exact integer
# arithmetic; there is no third-party dependency and no network access.
# Override the interpreter with e.g.  make PYTHON="uv run python" check-full

PYTHON ?= python3
LATEX  ?= pdflatex
LATEXFLAGS ?= -interaction=nonstopmode -halt-on-error

TESTS := tests

.PHONY: all check check-full paper sha256 clean help

all: check-full

help:
	@echo "targets: check check-full paper sha256 clean"

# ---------------------------------------------------------------------------
# Verification
# ---------------------------------------------------------------------------
# `check` runs the two fast components: the exact nu/tau reference values
# behind the sharpness statements, and the codegree-six lemma.  It exits
# nonzero if any check fails.
#
# `check-full` additionally runs the codegree-four and codegree-five lemmas,
# which are the slow ones.  Dated measurements belong in
# evidence/REPRODUCTION.md rather than in this target definition.

check:
	$(PYTHON) $(TESTS)/check_sharpness.py
	$(PYTHON) $(TESTS)/check_codegree6.py

check-full:
	$(PYTHON) $(TESTS)/check_sharpness.py
	$(PYTHON) $(TESTS)/check_codegree6.py
	$(PYTHON) $(TESTS)/check_codegree4.py
	$(PYTHON) $(TESTS)/check_codegree5.py

# ---------------------------------------------------------------------------
# Manuscript
# ---------------------------------------------------------------------------
# main.tex carries a manual thebibliography environment, so neither latexmk
# nor bibtex is required.  Three passes resolve cross-references and PDF
# bookmarks from section titles containing references.

paper: paper/main.pdf

paper/main.pdf: paper/main.tex
	cd paper && $(LATEX) $(LATEXFLAGS) main.tex
	cd paper && $(LATEX) $(LATEXFLAGS) main.tex
	cd paper && $(LATEX) $(LATEXFLAGS) main.tex

# ---------------------------------------------------------------------------
# Integrity manifest
# ---------------------------------------------------------------------------
# Hashes every tracked or untracked non-ignored repository file, excluding the
# manifest itself. This keeps newly created review records covered before the
# orchestrator stages them.

sha256:
	@mkdir -p evidence
	@git ls-files --cached --others --exclude-standard -z \
	  | tr '\0' '\n' \
	  | grep -v '^evidence/SHA256SUMS\.txt$$' \
	  | sort \
	  | xargs sha256sum > evidence/SHA256SUMS.txt
	@echo "wrote evidence/SHA256SUMS.txt"

clean:
	rm -f paper/*.aux paper/*.log paper/*.out paper/*.toc \
	      paper/*.bbl paper/*.blg paper/*.synctex.gz \
	      paper/*.fls paper/*.fdb_latexmk
	rm -rf tests/__pycache__ src/__pycache__
