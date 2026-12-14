# Final publication preflight — 2026-12-15

- The existing attribution to Darné, Proposition 7.13 (v3), is retained; no mathematical statement or proof changed.
- The Engel survey now links to arXiv:2306.06592; NTT also links to arXiv:1811.12074v1. Both preprint identities checked.
- Included the two computational scripts from pinned commit cc93a371137a41654a0728a4d2c6e7aa4110ceb1 with unchanged Git blob IDs (124356aabe0d9f8f29ac943a65e886023d0f582f and 75fb9bb2cc21bc391d9be01f40ac100fab0fa84a); both reproduced all expected output locally.
- Fresh local pdfLaTeX/BibTeX/pdfLaTeX/pdfLaTeX build: 18 pages, 22 entries, 28 bibliography URI annotations; no final warnings or overfull/underfull boxes. First 17 pages render identically to the prior release; page 18 visually inspected. Bibliography item spacing reduced to 1pt to fit the two additional references.
- Local source blob IDs: main.tex 64d5d9fcdd9eba1655e88e5491281feed47675ff, references.bib 387092df9de0a5209495a861cc02ce2457b2b21e.
- Release ZIP contains main.tex, references.bib, main.bbl and checks/{README.md,check_orbits.py,check_retractions.py}. CI now includes the supplementary checks.
- This is a preprint, not a claim of independent peer review or full formal verification.
