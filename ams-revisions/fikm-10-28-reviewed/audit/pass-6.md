# FIKM 10/28 — AMS / Hexagon audit, pass 6

16 December 2026. **INCOMPLETE AUDIT** under the extended 25-gate checklist; locally ready for a technical upload and preview, not certified for publication. Basis: retained v5 archive and repository source at daebed0e6396c1acf0149a83db14322dd79f667d. All seven canonical source Git blob IDs matched the local v5 archive. Passes 1–5 were recovered in distinct commits, with reports and artifact identity manifests. This is not independent peer review.

## New findings and corrections

- B02 / AMS-based house / minor: added verified issue numbers to Fenn–Jordan-Santana–Kauffman (145, nos. 1–3), Fukuda (57, no. 3), Jedlička–Pilitowska (38, no. 2), Jedlička–Pilitowska–Zamojska-Dzienio (223, no. 8 and 30, no. 3). Sources: https://www.sciencedirect.com/science/article/pii/S0166864104002044 ; https://www.cambridge.org/core/journals/bulletin-of-the-australian-mathematical-society/article/finitedimensional-simple-modules-over-quantised-weyl-algebras/C46F38F68DB6CF9BC35B1A39F2694D7A ; https://www.degruyterbrill.com/journal/key/form/38/2/html ; https://www.sciencedirect.com/science/article/pii/S0022404918302883 ; https://jedlicka.tf.czu.cz/publications/publ.html . Volčič publisher record confirms volume 499 and pp. 397–437, no issue asserted: https://www.sciencedirect.com/science/article/pii/S0021869317306634 .
- B04 / research integrity / minor: checked Fenn–Turaev arXiv:math/0610481v1, Lemma 4.3, Lemma 6.7 and the proof of Lemma 6.8(c). The scalar equation in the proof and the commutative-coefficient skew Laurent construction support the manuscript's attribution; the universal nonscalar construction is a separate claim. Added exact preprint locator and corrected the pinpoint to the relevant lemma and proof. https://arxiv.org/html/math/0610481v1 .
- B04 / research integrity / minor: checked Jedlička–Pilitowska, arXiv:2402.15652v3, Corollary 3.4: bijectivity follows from non-degeneracy in the sense of bijective local translations. The manuscript's 10B assumes global injectivity, surjective local translations and fixed-pair coverage, and addresses a different implication. Pin the preprint and its corollary number: https://arxiv.org/html/2402.15652v3 .
- S02: reread the transport lemma, automatic non-degeneracy theorem and categorical consequences in main.tex, and the explicit partial-switch construction, universal extension and domain-reflection contradiction in problem28c.tex. The fixed-pair uniqueness argument uses global injectivity; the inverse formula follows by solving the transport identity. The partial braid words have the same domain of successive kink pairs and act identically. These are targeted checks, not a comprehensive independent proof certification.
- S03: Kim–Lee–Sheikh publisher abstract and introduction confirm explicit free dibiquandles in Section 4; full section still unavailable. Existing attribution retained. https://www.sciencedirect.com/science/article/abs/pii/S0166864125001567 . Orza and Nikonov arXiv records revisited, no confirmed journal publication located in this search; retain preprint references.
- Venue: rechecked official https://hexagonmath.org/about (16 December). pdfLaTeX sources, ORCID-linked contributors, license/rights declarations, good-faith prior-work attribution, maximum ZIP 100 MiB and expanded total 250 MiB; moderation is not a correctness/novelty certificate. No authenticated form or generated preview inspected.
- AMS: handbook indexed abstract guidance checked; full original style guide not retrieved in this pass. Existing article class plus AMS environments and amsplain retained as agreed house profile, not a claim of formal compliance with a particular AMS journal.

## Local build / artifact check

Fresh pdfLaTeX (shell escape disabled), BibTeX (amsplain), three further pdfLaTeX passes; standalone source with the five inputs expanded and regenerated bibliography embedded, independently compiled from the ZIP in clean directory (four passes). Final logs: no Warning, Error, Overfull or Underfull matches. Canonical and standalone PDFs each 35 pages; 35/35 extracted texts, raster samples at 72 dpi and page link counts agree. Changed pages vs v5: 6–9, 31, 34, inspected as a montage; remaining 29 unchanged by raster comparison. All fonts embedded. 45 defined and cited bibliography keys, zero unused/undefined. 227 internal links resolve to valid destination pages; 73 unique external URL strings (not exhaustive live resolution). Both ZIP CRC tests passed; upload contains only main.tex. The only edits in the mathematical text are source locators and attribution wording; theorem statements and proofs unchanged.

## Checklist

| ID | Status | Evidence / limit |
|---|---|---|
| M01 | NOT CHECKED | Local/repository source match verified; authenticated Hexagon form unavailable. |
| M02 | PASS | Title and abstract unchanged, qualified claims retained. |
| M03 | PASS | Previously checked MSC and keywords unchanged. |
| S01 | PASS | Structure retained. |
| S02 | NOT CHECKED | Targeted proof checks above; full independent mathematical verification not established. |
| S03 | NOT CHECKED | KLS full Section 4 unavailable; no exhaustive priority conclusion. |
| T01 | PASS | Semantic theorem environments and numbering retained. |
| T02 | PASS | No new formula/notation defect in changed pages. |
| T03 | PASS | AMS packages; house profile. |
| T04 | PASS | Readable layout and bibliography. |
| B01 | PASS | 45/45 distinct cited and defined keys. |
| B02 | NOT CHECKED | Five verified issue corrections; full 45-record field-level reconciliation outstanding. |
| B03 | NOT CHECKED | 73 URI strings, not all independently resolved. |
| B04 | NOT CHECKED | Two additional source locators checked; not all source-to-claim links verified. |
| B05 | PASS | Fresh amsplain and embedded generated BBL. |
| R01 | NOT CHECKED | Existing provenance; contributor confirmations outstanding. |
| R02 | N/A | No computational certificate claimed. |
| C01 | PASS | Both fresh builds succeeded. |
| C02 | PASS | No final build warnings/errors/overfull/underfull matches. |
| P01 | PASS | Six changed pages visually inspected at overview scale; 29 raster-identical to v5. |
| P02 | PASS (local) | Embedded fonts, PDF title/author, internal destinations and external URL strings verified. |
| Z01 | PASS (local) | Safe standalone ZIP, pdfLaTeX, size within public limits; actual platform validator not tested. |
| Z02 | PASS | Identical 35-page outputs from exact local source and standalone archive; canonical TeX/BibTeX matched to repository blob identities. |
| Z03 | NOT CHECKED | No Hexagon preview. |
| Z04 | NOT CHECKED | Author rights, consent and submission attestations required. |

14 PASS, 10 NOT CHECKED, 1 N/A. The count includes venue and research-integrity gates, not merely AMS typography. Do not treat external or author checks as successful. The local upload may be used to generate a preview, but final deposit requires contributor decisions.

## Local artifact identity

See pass-6.sha256. Local source ZIP 55,960 bytes, standalone ZIP 46,571 bytes, local PDF 488,913 bytes, standalone main.tex 141,423 bytes. PDF transport may alter bytes; verify the exact downloaded bytes. These are local artifacts, not a platform-generated preview or GitHub CI package. Canonical source Git blob IDs (matching the audited local files): main.tex c6ccdd6099f4c1fa8dbd11f1e337b7e84a79fd1a, problem10c.tex c7e4a0696056271b565b42ecf24de68c864e4232, references.bib fb33b422b4aed8b68c03d771ab1e56c36e8d57fd. Unchanged TeX blobs as in v5. Generated main.bbl Git blob identity aaa4f05969e12c3d579f1e7da565139d45bfc0ad (not committed). The canonical source is committed in this audit pass; CI-generated files may be refreshed separately by the existing workflow.
