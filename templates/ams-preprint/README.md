# AMS-based preprint template

Copy the two source files into a new manuscript directory. Replace all placeholders, remove example statements and citations, confirm metadata and use the [house standard](../../PUBLICATION_STANDARD.md) and [checklist](../../PUBLICATION_CHECKLIST.md).

Build from that directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex
pdflatex -interaction=nonstopmode -halt-on-error -no-shell-escape main.tex
```

For a standalone Hexagon archive, replace the bibliography commands in a distribution copy with the generated main.bbl contents, then compile that exact copy and inspect the PDF. Keep canonical main.tex and references.bib separately. Do not claim a verified build before actually running it. Venue-specific requirements override the house template.
