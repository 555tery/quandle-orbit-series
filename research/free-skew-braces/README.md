# Free skew braces and free Yang–Baxter solutions

Research manuscript addressing questions in [Jespers et al., arXiv:2606.27056v2](https://arxiv.org/abs/2606.27056v2). The arguments are intended for independent mathematical review.

## Manuscript for the authors

**Free skew braces and free Yang–Baxter solutions: explicit models and residual finiteness** — Danil Pokulevskii, 12 December 2026; expanded revision 28 December 2026.

- [Current PDF (20 pages)](free-braces-and-YBE.pdf)
- [Complete LaTeX source](free-braces-and-YBE.tex)
- [Minimal source archive](free-braces-and-YBE-source.zip)
- [Dated revision, audit and checksums](revisions/2026-12-28/)
- [Previous 12 December PDF, archived at its original commit](https://github.com/555tery/quandle-orbit-series/blob/59fa726ac41b1566a85acab4438565bc07eb7657/research/free-skew-braces/free-braces-and-YBE.pdf)

The expanded manuscript includes an explicit model of free bijective nondegenerate solutions and their product decomposition into the free injective solution and the integer shift solution. It gives a two-family finite-detection criterion, residual finiteness results, partial Nielsen–Schreier theorems, a negative answer to Question 3.9, a Burnside counterexample for arbitrary equational subvarieties and the additive-freeness answer to Question 8.6. The general Nielsen–Schreier problem remains open. The final provenance section distinguishes prior literature, the author's earlier results and additions in this revision. Substantive AI assistance is disclosed; neither independent peer review nor world priority is asserted.

## Earlier research notes

| Result | Read | LaTeX |
| --- | --- | --- |
| Q-21: unrestricted residual finiteness of free skew braces | [Markdown](Q-21-residual-finiteness.md) | [Source](Q-21-residual-finiteness.tex) |
| Q-38: negative answer to Question 3.9 | [Markdown](Q-38-free-YBE-injectivity.md) | [Source](Q-38-free-YBE-injectivity.tex) |
| Unrestricted free solutions: rack model and residual finiteness | [Markdown](free-YBE-residual-finiteness.md) | Included in manuscript |

## Follow-up research and updated literature (28 December 2026)

The following dated notes record the fresh author/literature audit and AI-assisted proof candidates, separately from the frozen 20-page revision. They have undergone Astra mathematical checks but not independent scientific peer review.

- [Literature and open-question inventory](LITERATURE-QUESTIONS-2026-12-28.md)
- [Full right-nilpotent free solutions, including noninjective ones](RNS-FULL-2026-12-28.md)
- [Residual right nilpotence of unrestricted free skew braces](RESIDUAL-RIGHT-NILPOTENCE-2026-12-28.md)
- [Fixed-prime finite separation and multipermutation solutions](FIXED-PRIME-SEPARATION-2026-12-28.md)

## Build locally

With a standard TeX Live installation, run three times from this directory:

    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error free-braces-and-YBE.tex

The bibliography is embedded in the source. The [manuscript build workflow](../../.github/workflows/build-ybe-manuscript.yml) remains available.
