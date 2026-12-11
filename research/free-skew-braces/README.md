# Two questions on free skew braces and free YBE solutions

Standalone research drafts addressing questions in [Jespers et al., arXiv:2606.27056v2](https://arxiv.org/abs/2606.27056v2). These notes retain the proof status and provenance of Issue #64 and are intended for mathematical review.

| Result | Read | LaTeX |
| --- | --- | --- |
| Q-21: unrestricted residual finiteness of free skew braces | [Markdown](Q-21-residual-finiteness.md) | [Source](Q-21-residual-finiteness.tex) |
| Q-38: negative answer to Question 3.9 | [Markdown](Q-38-free-YBE-injectivity.md) | [Source](Q-38-free-YBE-injectivity.tex) |

Q-21 includes the construction of the free object; Q-38 is independent of it. The additional strong-biquandle claim in Q-21 is not part of these two notes. Neither note claims independent peer review or certified priority.

## Build the PDFs

With a standard TeX Live installation (including amsmath, mathtools, lmodern, microtype, hyperref and titlesec), run from this directory:

```sh
pdflatex -halt-on-error Q-21-residual-finiteness.tex
pdflatex -halt-on-error Q-38-free-YBE-injectivity.tex
```
