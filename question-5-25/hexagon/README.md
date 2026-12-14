# Pell-Number Filtrations of Quandle Orbit Series and Unbounded Reductivity Indices

Danil Pokulevskii — Novosibirsk State Technical University. Documentation synchronized 15 December 2026.

## Current Hexagon preparation

The current manuscript has **18 pages and 22 references** in AMS bibliography style. The exact single-file upload `BCNW-Q5-25-Hexagon-upload.zip` was accepted for processing into a Hexagon draft and produced a preview. This is not confirmation of publication.

- [Pinned current AMS source and bibliography](https://github.com/555tery/quandle-orbit-series/tree/411587d6ebef3dd32bc4ec9bff699398b98da516/ams-revisions/q525-reviewed) (commit `411587d6ebef3dd32bc4ec9bff699398b98da516`).
- [Repository CI PDF](https://github.com/555tery/quandle-orbit-series/blob/ccd46663d7c2289efe251adac1204a40f89340cc/ams-revisions/q525-reviewed/paper.pdf) and [CI source ZIP](https://github.com/555tery/quandle-orbit-series/blob/ccd46663d7c2289efe251adac1204a40f89340cc/ams-revisions/q525-reviewed/submission.zip) — separate from the exact single-file Hexagon upload.
- [Current submission metadata and exact upload/preview SHA-256 values](submission-metadata.txt).
- [Current result-by-result novelty audit](NOVELTY_AUDIT.md).
- [Final preflight](https://github.com/555tery/quandle-orbit-series/blob/411587d6ebef3dd32bc4ec9bff699398b98da516/ams-revisions/q525-reviewed/FINAL_PREFLIGHT.md) and [bibliography audit](https://github.com/555tery/quandle-orbit-series/blob/411587d6ebef3dd32bc4ec9bff699398b98da516/ams-revisions/q525-reviewed/BIBLIOGRAPHY_AUDIT.md).
- [Reproducible checks](https://github.com/555tery/quandle-orbit-series/tree/411587d6ebef3dd32bc4ec9bff699398b98da516/ams-revisions/q525-reviewed/checks), [research thread #14](https://github.com/555tery/quandle-orbit-series/issues/14).

The exact local upload ZIP contains only `main.tex` with an embedded AMS bibliography (26,170 bytes ZIP; 75,038 bytes TeX). The platform preview contains 18 pages. See the metadata for full checksums. These two exact local artifacts were not added to the repository by this documentation-only commit. The CI PDF and ZIP above have different byte identities and the CI ZIP must not be mistaken for the actual upload.

## Mathematical scope

The article gives both negative answers to BCNW Question 5.25, with the main quantitative contributions being the exact Pell-number principal orbit filtration, its general coefficient-algebra extension, exact orbit sizes and branching, and a restricted minimum-order theorem with equality characterization. It also gives exact unitriangular retraction sizes, the cubic filtration for the earlier NTT group, and the refined left Engel bound in Proposition 2.4, `def_K(<a>) <= 1+(s-1)(d-1)`. Corollary 2.5 gives `j(Q) <= 2d-1` in its stated setting; the known BCNW extension principle also implies it.

Classical group constructions and overlapping work are credited. No claim of global optimality, exclusive priority, independent specialist review or complete formal verification is made. Computational checks are supplementary to symbolic proofs.

## Historical files in this directory

The adjacent [main.tex](main.tex), [paper.pdf](paper.pdf) and [submission.zip](submission.zip) are preserved **historical artifacts**, not the current upload package. The [historical preparation record](https://github.com/555tery/quandle-orbit-series/tree/cc93a371137a41654a0728a4d2c6e7aa4110ceb1/question-5-25/hexagon) remains immutable. Earlier draft build logs, metadata and audit text can be recovered from Git history. The [earlier manuscript](../q525_preprint_en.tex) is retained.

For a fresh build, use the pinned AMS source above with pdfLaTeX, BibTeX and two further pdfLaTeX passes. For a single-file upload, embed the generated bibliography and compile with pdfLaTeX. See [Hexagon rules](https://hexagonmath.org/about). The authenticated form and final deposit status are not independently verified. No mathematical text, PDF or ZIP is changed by this documentation update.
