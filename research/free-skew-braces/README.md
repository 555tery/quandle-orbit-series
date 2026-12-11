# Free skew braces and free Yang–Baxter solutions

Research manuscript addressing questions in [Jespers et al., arXiv:2606.27056v2](https://arxiv.org/abs/2606.27056v2). The arguments are intended for independent mathematical review.

## Manuscript for the authors

**Free skew braces and free Yang–Baxter solutions: explicit models and residual finiteness** — Danil Pokulevskii, 12 December 2026.

- [Reviewed LaTeX source](free-braces-and-YBE.tex)
- [Compiled PDF](free-braces-and-YBE.pdf), generated from this source by the [manuscript build workflow](../../.github/workflows/build-ybe-manuscript.yml).

The manuscript contains self-contained proofs of residual finiteness and group freeness for unrestricted free skew braces; residual finiteness of free nondegenerate bijective solutions; the negative answer to Question 3.9; finite detection of identities in the full solution and injective-solution categories; a counterexample to the universal-subvariety interpretation of Conjecture (★); and the affirmative answer to Question 8.6. The general Nielsen–Schreier problem and its partial results are not included. No independent peer review or certified priority is claimed. Substantive AI assistance is disclosed in the manuscript. The revised 14-page version includes all eleven solution identities, a direct proof of the diagonal and derived rack properties, the structure-brace quotient construction and universal property, the injectivisation argument and its exact fibres, and the localization proof of the radical-ring model. These specialized ingredients are proved in the manuscript, with attribution to the literature. The second review revision expands the discussion of earlier constructions, clarifies the scope of the open questions and solution signature, and proves the precise ranks of the underlying free groups and the additive group of the free commutative radical ring.

## Earlier research notes

| Result | Read | LaTeX |
| --- | --- | --- |
| Q-21: unrestricted residual finiteness of free skew braces | [Markdown](Q-21-residual-finiteness.md) | [Source](Q-21-residual-finiteness.tex) |
| Q-38: negative answer to Question 3.9 | [Markdown](Q-38-free-YBE-injectivity.md) | [Source](Q-38-free-YBE-injectivity.tex) |
| Unrestricted free solutions: rack model and residual finiteness | [Markdown](free-YBE-residual-finiteness.md) | Included in manuscript |

## Build locally

With a standard TeX Live installation, run twice from this directory:

    pdflatex -halt-on-error free-braces-and-YBE.tex
    pdflatex -halt-on-error free-braces-and-YBE.tex
