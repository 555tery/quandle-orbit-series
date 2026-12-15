# Recovered audit pass 5

Original local audit performed before GitHub access was restored. This commit recovers the exact canonical TeX and BibTeX sources (Git blob identities verified against retained local ZIP). Original report follows; its statements about no repository changes were true at the time of audit. The SHA-256 file alongside records actual retained local artifacts, not the old CI artifacts. PDF/ZIP bytes and generated BBL are not uploaded in this recovery commit. Existing repository paper.pdf/submission.zip/SOURCE_COMMIT refer to the previous CI build until rebuilt. No final Hexagon submission or independent specialist review is claimed.

---

# FIKM 10/28 — AMS / Hexagon audit, pass 5

16 December 2026. **INCOMPLETE AUDIT — technical candidate, not a Hexagon deposit.** Audit basis: actual v4 source and PDF, previous checklist and exact standalone archive. Installed skill failed internally; saved instructions from ams-preprint-audit.zip used. GitHub fetch returned linked-account error. No repository changes.

## New findings

- B02 / AMS-based house / minor: Horvat, *The topological biquandle of a link*, Pacific J. Math. 302 (2019), no. 2, 627–644. Issue confirmed by publisher's volume table: https://msp.org/pjm/2019/302-2/pjm-v302-n2-p13-s.pdf#page=11 (indexed publisher TOC); author and pagination confirmed https://msp.org/index/ail.php?jpath=pjm&l=H. Added number=2 to Horvat.
- B02 / AMS-based house / minor: Ishikawa, *Knot quandles vs. knot biquandles*, Int. J. Math. 31 (2020), no. 2, 2050015. Issue confirmed at https://cir.nii.ac.jp/crid/1360021393778546944 and author-paper imprint indexed at https://www.researchgate.net/publication/337698609_Knot_quandles_vs_knot_biquandles. Added number=2 to ish20.
- Other targeted identity checks: post24 (https://www.sciencedirect.com/science/article/pii/S0393044024000305), bns22 (https://www.sciencedirect.com/science/article/pii/S0022404921002772), CCS (https://openurl.ebsco.com/contentitem/gcd%3A159106457?crl=f&id=ebsco%3Agcd%3A159106457&jrnl=02194988&sid=EBSCO%3Applink%3Acrawler-gcd), CJAV (https://www.sciencedirect.com/science/article/pii/S0021869322003520), CVA26 (https://www.sciencedirect.com/science/article/pii/S0021869326001444), CohnFIR (https://www.cambridge.org/core/books/free-ideal-rings-and-localization-in-general-rings/4BA47174BC03639C2311D7E5929079AB), BKK (https://www.mathnet.ru/eng/mmj279; author name variant in database, original English title retained), FIKM (https://impan.pl/en/publishing-house/banach-center-publications/all/103), FJK (https://www.sciencedirect.com/science/article/pii/S0166864104002044), BSS19 (https://arxiv.org/abs/1805.07630; both Singh authors confirmed), Volcic18 (https://www.sciencedirect.com/science/article/pii/S0021869317306634), Stanovsky (https://www.karlin.mff.cuni.cz/~stanovsk/publications.htm). No new identity mismatch in these checks. Search records do not establish verification of every bibliographic field or every live URL. DGO96 DOI redirect failed; corroborated by indexed records, not declared live. Orza20 and Nikonov retained as preprints; no confirmed journal metadata found. BavulaQWA final issue/volume still unconfirmed.
- S03 / research integrity: Kim–Lee–Sheikh publisher page https://www.sciencedirect.com/science/article/abs/pii/S0166864125001567 confirms Section 4 constructs free dibiquandles. Full text of Section 4 not retrieved. The existing manuscript credits this prior work, explains a conditional universal-property reduction for matching signatures, and limits the comparison to the associated-quandle basis and algorithm; no exclusive-priority conclusion established. A full overlap check remains outstanding.
- S02 / research integrity: reread the actual proofs of Lemmas free:table, free:finitetable, free:finitequotient and Theorem free:resfinite (problem28a.tex). In the finite completion, assign each old row missing its own output one distinct fresh column. The unused columns then number exactly the new rows; matching these witnesses completes the diagonal before filling rows independently. The finite-index subgroup inside the kernel of the lambda action can be refined to a characteristic finite-index subgroup of the additive free group, ensuring the quotient operations descend. These steps support the claimed separation; this is targeted AI-assisted checking, not independent peer review. Also reread problem28c.tex: the minimal graph-of-kink domain makes both partial braid words identity on the same triples, and the one-point total target and two-point transposition target yield the stated domain-reflection contradiction. No new mathematical edit in this pass.
- AMS guidance: indexed AMS Author Handbook excerpt https://www.ams.org/arc/journals/packages/proc/proc_amslatex/Author_Handbook_Journals.pdf#page=8 confirms abstract guidance and title capitalization conventions. The current abstract has no numbered citations. Full handbook not independently retrieved in this pass; no assertion of formal compliance with a particular AMS journal's submission requirements. Article class plus AMS packages is a house choice for Hexagon.

## Reproducible technical check

- Canonical build: pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex; /usr/bin/bibtex.original main; three further pdfLaTeX passes. Standalone: expanded five inputs and replaced bibliography commands with fresh main.bbl; four pdfLaTeX passes, shell escape off. Both final logs and BibTeX output have no Warning, Overfull, Underfull, or Error diagnostics.
- Canonical and standalone PDFs: 35 pages; identical extracted text, raster samples at 72 dpi, and per-page link counts. Actual v4 delivered PDF and retained v4 local build likewise match on all 35 pages by the same measures, despite different byte hashes. v5 vs actual v4: text/raster difference only p. 34; p. 34 inspected at 108 dpi. All 34 other pages raster-identical; prior visual audit retained. No mathematical source file changed, verified byte-by-byte from v4 ZIP.
- 45 distinct defined/cited keys; no unused or missing keys. 227 internal annotations resolve to valid named destinations; 72 unique external URI strings, not all tested live. All fonts embedded (pdffonts). PDF metadata title/author match source. Archive CRC and contents checked; standalone contains only main.tex. No venue preview/form or publication status inspected.

## Checklist

| ID | Status | Evidence / limit |
|---|---|---|
| M01 | NOT CHECKED | Local title/author/affiliation/ORCID consistent with previous candidate; current branch and authenticated form unavailable. |
| M02 | PASS | Title and abstract appropriately qualified; no new result claims added. |
| M03 | PASS | Previously checked MSC 57K12, 20N02, 16T25, 16S36, 16S85 unchanged. Actual venue choices not confirmed. |
| S01 | PASS | Structure, six subquestions, definitions, proofs, scope, provenance retained. |
| S02 | NOT CHECKED | Targeted proof checks on free tables, finite quotients and partial switches this pass; earlier signed crossing argument retained. Full independent review outstanding. |
| S03 | NOT CHECKED | KLS publisher preview confirms prior free dibiquandle construction; full Section 4 not retrieved. Earlier source comparisons retained. |
| T01 | PASS | Consistent AMS theorem styles and numbering. |
| T02 | PASS | No identified blocking notation/formula layout defect; changed geometry proof and bibliography checked; all other typesetting retained, pagination regression checked. |
| T03 | PASS | AMS math packages, article class accepted by house style. |
| T04 | PASS | 35 pages, readable bibliography at body font size, no orphan single-entry page. |
| B01 | PASS | 45 unique citation keys, all cited, no undefined or unused keys. |
| B02 | NOT CHECKED | Two issue numbers fixed; targeted metadata identity checks documented above; not all 45 fully revalidated. |
| B03 | NOT CHECKED | 72 unique URI strings; 227 named internal links resolve. Some DOI/publisher pages unavailable; complete live verification outstanding. |
| B04 | NOT CHECKED | Cohn, JLP26 and Nikonov examined previously; Fenn Lemma 2.2 and Winter Theorem 25 previously checked; Ishikawa–Tanaka Fig. 2 inspected this pass; not all 45 source-to-claim links independently verified. |
| B05 | PASS | Fresh amsplain generation, 45 entries, zero final BibTeX warnings; generated bibliography embedded exactly. |
| R01 | NOT CHECKED | AI-use statement retained; author must verify provenance, actual human review and declarations. |
| R02 | N/A | Symbolic proofs rather than computational certificate; no Lean verification claimed. |
| C01 | PASS | Canonical sources and single-file upload independently compiled with pdfLaTeX and shell escape disabled. |
| C02 | PASS | Final logs contain no Warning, Overfull or Underfull diagnostics. |
| P01 | PASS | Only page 34 changed from v4; inspected at 108 dpi. Remaining 34 pages raster-identical, prior visual checks retained. |
| P02 | PASS (local) | Fonts embedded; 227 internal annotations resolve; 72 distinct external link strings. |
| Z01 | PASS (local) | Upload ZIP only main.tex with expanded inputs and embedded bibliography; CRC passes. Actual venue acceptance not tested for this work. |
| Z02 | PASS | Canonical and standalone PDF text and render match on all 35 pages. Exact local artifacts identified below. Repository source commit still unverified. |
| Z03 | NOT CHECKED | No platform-generated Hexagon preview. |
| Z04 | NOT CHECKED | Author confirmation of rights, license and submission declarations outstanding. |


14 PASS, 10 NOT CHECKED, 1 N/A. No new blocker identified in the editorial and local-build checks. These gates include our research-integrity and venue checks, not just AMS typesetting rules. Do not count unavailable author declarations, external sources or platform preview as passes.

## Artifact identity

Actual v4 distributed PDF: 587168 bytes; SHA-256 a650d981356adfc3b9f1041163b4baf9043b292246bb487011014d1968755c60. Its retained local build: 488586 bytes; SHA-256 17248da31ac75b6cd58e95a4ab59658918a63b6236186e4ecc94ce78cb976cea. All 35 page texts, raster samples and page link counts agree; byte identity differs.

Exact v5 files at generation:

FIKM-10-28-AMS-v5.pdf: 488640 bytes; SHA-256 0dff73cdd8acc2e198670d745e6bfc519d5120c6b20b654ce3b9c6ca2277794c
FIKM-10-28-AMS-v5-source.zip: 55750 bytes; SHA-256 e08060506b75c86e00f05c890533dcfb3403383ed7bcfcf98eac627238ab23b2
FIKM-10-28-Hexagon-v5.zip: 46350 bytes; SHA-256 93e02371dd73d3f7ae36f198635c913280d64ada89d2842c1239b3ed21a7a1d9
main.tex: 141248 bytes; SHA-256 1bed8c43af662fd468bea33f9bf638fbaa4d50471c2a7d65245d2d9f136ec51d

Verify hashes of downloaded bytes before using the manifest; a transport-transformed PDF may retain content but change its hash. The final Hexagon preview is a separate artifact.
