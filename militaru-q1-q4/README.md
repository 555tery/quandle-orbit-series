# Militaru: Questions 1 and 4

Working manuscript by Danil Pokulevskii, in the house layout used for [Additive Stabilization](https://hexagonmath.org/2612.01373v1). This branch is a repository draft, not a Hexagon deposit.

- [Revised manuscript PDF](paper.pdf) (11 pages), [LaTeX source](main.tex), and [standalone pdfLaTeX source archive](submission.zip).
- [Short standalone Q1 note](q1-note/militaru-q1.pdf).
- [Finite certificate replay](verify.py), [prior observed replay output](CERTIFICATES.txt), and [artifact hashes](SHA256SUMS).
- Research threads: [Q1, #123](https://github.com/555tery/quandle-orbit-series/issues/123) and [Q4, #126](https://github.com/555tery/quandle-orbit-series/issues/126).

The [12 December record](https://github.com/555tery/quandle-orbit-series/issues/123#issuecomment-7640367132) gives the arbitrary-group criterion and Aut = Inn construction. It predates the [24 December revision of Pomirleanu’s finite criterion](https://github.com/sparklesviii23/solved-conjectures/blob/895c078e577913b217af8c837df5558ccec2cfe1/results/abstract-algebra/bucharest-algebra-69-militaru-2026/obstruction.md). Section 2 compares the finite criteria and gives a worked example.

Theorems 4.4 and 5.2 establish transfer for two classes of infinite nilpotent groups. Theorems 6.2 and 6.3 restrict possible counterexamples. The latter requires full linear image. Unrestricted Q4 remains open.

Run `pdflatex -jobname=paper main.tex` twice. Run `python3 verify.py` to reproduce CERTIFICATES.txt. The source archive contains main.tex alone.
