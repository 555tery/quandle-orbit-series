# Free skew braces and free Yang–Baxter solutions

Danil Pokulevskii — expanded revision, 28 December 2026.

This directory is a publication candidate; the 12 December 2026 version remains unchanged in the public record. It is intended for independent mathematical review and not a declaration of peer-reviewed correctness or priority.

- `free-braces-and-YBE.pdf`: self-contained manuscript.
- `free-braces-and-YBE.tex`: complete LaTeX source, including bibliography.
- `free-braces-and-YBE-source.zip`: minimal single-file source archive (`main.tex`).
- `AUDIT.md`: revision, scientific scope, and technical checks.
- `SHA256SUMS`: hashes of the manuscript and source package.

## Reproduction

Unzip the source archive in a new directory with a standard TeX Live installation, and run:

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The references are embedded; BibTeX is not needed. Scientific provenance and the declaration of AI assistance appear at the end of the paper. The original manuscript is publicly linked from [this issue](https://github.com/Properzi/Rump.jl/issues/4).
