# The asymptotic order of the prime plateau in mixed van der Waerden numbers

Public collaborative manuscript draft, not a finished preprint.

## Work split (proposed)
- Danil Pokulevskii (@555tery): outline, mathematical exposition of upper and lower bounds.
- Igor Silva (@igor9silva): verified quantitative bounds, Lean formalization, reproducibility.
- Joint: theorem statements, proof review, bibliography, authorship details and final approval.

## Sources
- [Collaboration discussion](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7655378309)
- [Research log 9: adaptive upper bound](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649)
- [Research log 11: unrestricted lower bound](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925)
- [Lean lower-bound endpoint and finite upper transfer](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7264568163)

## Build
From this directory, run `pdflatex -interaction=nonstopmode -halt-on-error main.tex` twice (or `latexmk -pdf main.tex`). For a Hexagon source archive, use `zip -X submission.zip main.tex sections/*.tex`. Do not include Lean sources in the deposit. See [submission metadata](submission-metadata.txt). The initial manuscript compiled successfully; the branch automatically rebuilds the PDF and source archive when TeX changes. This draft is not yet jointly approved.

## Small exact examples
Run `python3 verify_small_plateau.py` in this directory to reproduce the three values and transversal witnesses in Section 5. The algorithm branches on every vertex of an uncovered progression, with a disjoint-edge lower bound; it uses only the Python standard library. The main asymptotic proof does not depend on these computations.

## Formal verification
[Two-sided theorem and replay record](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7265059068). The mathematical exposition and formalized proof are not identical line by line.

## Collaboration
Open pull requests targeting `prime-plateau-paper`, not `main`. Keep the asymptotic theorem distinct from the existence and value of a leading constant. Verify the precise formalization scope and licensing before importing Lean sources. No Lean source is copied into this draft.
