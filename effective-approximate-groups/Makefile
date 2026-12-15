PDFLATEX = pdflatex -halt-on-error -file-line-error -interaction=nonstopmode

.PHONY: pdf check snapshot arxiv clean

pdf:
	cd paper && $(PDFLATEX) main.tex
	cd paper && bibtex main
	cd paper && $(PDFLATEX) main.tex
	cd paper && $(PDFLATEX) main.tex

check: pdf
	@LC_ALL=C awk 'tolower($$0) ~ /warning[ :-]|overfull|underfull|missing character|undefined (reference|citation)|^no file main\.bbl/ \
		{ print; bad = 1 } END { exit bad }' paper/main.log paper/main.blg

snapshot: check
	cp paper/main.pdf effective-approximate-groups.pdf

arxiv: check
	tar -czf arxiv.tar.gz -C paper main.tex main.bbl

clean:
	rm -f arxiv.tar.gz $(addprefix paper/main.,aux bbl blg log out pdf toc fls fdb_latexmk synctex.gz)
