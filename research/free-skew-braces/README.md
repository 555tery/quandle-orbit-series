# Free skew braces and free Yang–Baxter solutions

Research drafts addressing questions in [Jespers et al., arXiv:2606.27056v2](https://arxiv.org/abs/2606.27056v2). The arguments retain their draft status and are intended for independent mathematical review.

## Consolidated manuscript

**[Free skew braces and free Yang–Baxter solutions: explicit models and residual finiteness (LaTeX)](free-braces-and-YBE.tex)**

The self-contained manuscript combines the free-table construction, residual finiteness of free skew braces, the twisted free-rack model, residual finiteness of unrestricted free solutions, the exact fibres of injectivisation, and a separate affirmative argument for Question 8.6. It explicitly leaves the Nielsen–Schreier problem and Conjecture (*) for arbitrary subvarieties open. No independent peer review or certified priority is claimed.

## Earlier research notes

| Result | Read | LaTeX |
| --- | --- | --- |
| Q-21: unrestricted residual finiteness of free skew braces | [Markdown](Q-21-residual-finiteness.md) | [Source](Q-21-residual-finiteness.tex) |
| Q-38: negative answer to Question 3.9 | [Markdown](Q-38-free-YBE-injectivity.md) | [Source](Q-38-free-YBE-injectivity.tex) |
| Unrestricted free solutions: rack model and residual finiteness | [Markdown](free-YBE-residual-finiteness.md) | Included in manuscript |

Q-21 includes the construction of the free object; Q-38 also has an independent two-element obstruction proof. The additional strong-biquandle claim in Q-21 is not needed for the consolidated manuscript.

## Build the consolidated PDF

With a standard TeX Live installation, run twice from this directory:

    pdflatex -halt-on-error free-braces-and-YBE.tex
    pdflatex -halt-on-error free-braces-and-YBE.tex
