# Recovered audit pass 4

Original local audit performed before GitHub access was restored. This commit recovers the exact canonical TeX and BibTeX sources (Git blob identities verified against retained local ZIP). Original report follows; its statements about no repository changes were true at the time of audit. The SHA-256 file alongside records actual retained local artifacts, not the old CI artifacts. PDF/ZIP bytes and generated BBL are not uploaded in this recovery commit. Existing repository paper.pdf/submission.zip/SOURCE_COMMIT refer to the previous CI build until rebuilt. No final Hexagon submission or independent specialist review is claimed.

---

# FIKM 10/28 — AMS / Hexagon audit, pass 4

16 December 2026. **INCOMPLETE AUDIT — local technical candidate, not a deposit.** Previous audit passes remain historical; this pass focuses on the geometric crossing argument, one incomplete citation, and artifact identity. Installed skill returned internal error; saved SKILL.md and checklist used. GitHub linked-account error persists. No repository changes.

## New scientific check — 28B, Lemma 6.2, p. 26

Compared the local crossing convention with Figure 2, p. 4 of Ishikawa–Tanaka, arXiv:1912.12917v2 (https://arxiv.org/pdf/1912.12917). For an overstrand directed along the negative second coordinate, the positive planar normal is the first coordinate. With upward height, the ordered first-coordinate/height plane has oriented normal equal to the overstrand tangent. The based loop a^{-1} delta c goes down on the negative side, across beneath the overstrand and up on the positive side, so it represents the positive transported meridian m_b. Hence the relative classes obey c=a·m_b, giving m_c=m_b^{-1}m_a m_b. The understrand orientation does not alter the normal-side ordering. Added this argument explicitly in problem28b.tex, without changing the theorem statement. This addresses the sign issue raised in pass 3; it does not establish independent expert review of the entire geometry section or other results. The previously checked finite-block/colimit and relative-path arguments are unchanged.

## Bibliography and novelty

BavulaQWA: changed a preprint-only entry to J. Algebra Appl. (2026), article 2650248, published online 3 June 2025, retaining the DOI and arXiv identifier. The article imprint is visible in the publisher-preview text at https://www.researchgate.net/publication/391298066_Classifications_of_prime_ideals_and_simple_modules_of_the_quantum_Weyl_algebra_A1q_q_is_a_root_of_unity ; the author's university page https://sheffield.ac.uk/mps/people/all-academic-staff/vladimir-bavula confirms the journal. DOI redirect failed; volume and issue remain unverified, so neither is invented. The KLS publisher page (https://www.sciencedirect.com/science/article/abs/pii/S0166864125001567) confirms the free dibiquandle construction and Section 4 topic. Full proof remains inaccessible, so this does not settle overlap with the free associated-quandle basis. No new priority claim. Other bibliography records unchanged. Official AMS documentation was not fully retrievable; this is an AMS-based house audit rather than formal certification.

## Artifact identity correction for v3

Actual delivered PDF: 586393 bytes, SHA-256 31e7915480831fee1dcd8d2af4cfa77f4dfd1433987bdef63384ea2c6c9ee2f2. Previous manifest described the local build (487964 bytes, SHA-256 aaed0c6e258717068439f4e4b4fd9e58f017106171adc4c8f9e713ea47efee2e). Direct PyMuPDF comparison: 35/35 extracted page texts equal, 35/35 raster samples at 72 dpi equal, 35/35 per-page link counts equal. Source and upload ZIP hashes agree with pass 3. Cause of PDF byte difference not established. Historical files untouched.

## Current technical checks

Regenerated amsplain bibliography from canonical sources using pdfLaTeX -no-shell-escape and /usr/bin/bibtex.original main, followed by repeated pdfLaTeX until stable. Independently compiled expanded upload main.tex four times with pdfLaTeX -no-shell-escape. Final logs (canonical, upload and BibTeX) contain no Warning, Overfull, Underfull or Error diagnostics. Both PDFs are 35 A4 pages; extracted text and 72-dpi raster samples match on all 35 pages. Relative to v3, 27/35 rasters unchanged, pages 26–33 changed due to added paragraph and citation. Overview images of changed pages inspected; no orphan single-provenance page. All 45 cited keys defined once, none unused. 227/227 named internal destinations resolve, 72 unique external URI strings (not verified live); embedded fonts. Both ZIP CRC tests passed. Upload contains main.tex only. Main text edited only in problem28b.tex; references.bib changed only BavulaQWA; BBL regenerated. No author/license/metadata claim change. Venue preview and authenticated submission form not inspected. Prior venue rules check retained from pass 3.

## Current checklist (25 gates)

| ID | Status | Evidence / limit |
|---|---|---|
| M01 | NOT CHECKED | Local title/author/affiliation/ORCID consistent with previous candidate; current branch and authenticated form unavailable. |
| M02 | PASS | Title and abstract appropriately qualified; no new result claims added. |
| M03 | PASS | Previously checked MSC 57K12, 20N02, 16T25, 16S36, 16S85 unchanged. Actual venue choices not confirmed. |
| S01 | PASS | Structure, six subquestions, definitions, proofs, scope, provenance retained. |
| S02 | NOT CHECKED | Earlier targeted checks retained; explicit signed local crossing transfer added in Lemma 6.2 (see below). Full independent review of all proofs remains outstanding. |
| S03 | NOT CHECKED | Original FIKM problems checked in pass 1; JLP26 and Nikonov comparisons checked further. Full Kim–Lee–Sheikh §4 unavailable, exhaustive priority search incomplete. |
| T01 | PASS | Consistent AMS theorem styles and numbering. |
| T02 | PASS | No identified blocking notation/formula layout defect; changed geometry proof and bibliography checked; all other typesetting retained, pagination regression checked. |
| T03 | PASS | AMS math packages, article class accepted by house style. |
| T04 | PASS | 35 pages, readable bibliography at body font size, no orphan single-entry page. |
| B01 | PASS | 45 unique citation keys, all cited, no undefined or unused keys. |
| B02 | NOT CHECKED | BavulaQWA updated to journal publication, article 2650248; final issue/volume not verified. Not all 45 records independently revalidated. |
| B03 | NOT CHECKED | 72 distinct URI links encoded, 227 named internal destinations resolve; not all external URLs opened/verified live. |
| B04 | NOT CHECKED | Cohn, JLP26 and Nikonov examined previously; Fenn Lemma 2.2 and Winter Theorem 25 previously checked; Ishikawa–Tanaka Fig. 2 inspected this pass; not all 45 source-to-claim links independently verified. |
| B05 | PASS | Fresh amsplain generation, 45 entries, zero final BibTeX warnings; generated bibliography embedded exactly. |
| R01 | NOT CHECKED | AI-use statement retained; author must verify provenance, actual human review and declarations. |
| R02 | N/A | Symbolic proofs rather than computational certificate; no Lean verification claimed. |
| C01 | PASS | Canonical sources and single-file upload independently compiled with pdfLaTeX and shell escape disabled. |
| C02 | PASS | Final logs contain no Warning, Overfull or Underfull diagnostics. |
| P01 | PASS | 27 of 35 pages raster-identical to v3; pp. 26–33 inspected in overview; no clipping or orphan page identified. Prior visual checks retained for unchanged pages. |
| P02 | PASS (local) | Fonts embedded; 227 internal annotations resolve; 72 distinct external link strings. |
| Z01 | PASS (local) | Upload ZIP only main.tex with expanded inputs and embedded bibliography; CRC passes. Actual venue acceptance not tested for this work. |
| Z02 | PASS | Both canonical and upload builds: identical extracted text and raster samples on all 35 pages. Actual v3 release bytes recorded below; v3 delivered PDF / build byte discrepancy documented below. |
| Z03 | NOT CHECKED | No platform-generated Hexagon preview. |
| Z04 | NOT CHECKED | Author confirmation of rights, license and submission declarations outstanding. |


14 PASS, 10 NOT CHECKED, 1 N/A. The sign check narrows S02 but does not complete independent mathematical review. The lack of a full KLS comparison remains material to S03; metadata completeness and live-link checks remain distinct.

## Exact local artifact manifest (at generation)

FIKM-10-28-AMS-v4.pdf: 488586 bytes; SHA-256 17248da31ac75b6cd58e95a4ab59658918a63b6236186e4ecc94ce78cb976cea
FIKM-10-28-AMS-v4-source.zip: 55848 bytes; SHA-256 7ac4ad695e8b825dd08a691fbb596c42370258fd88c7b706bbd5abafe3ff575d
FIKM-10-28-Hexagon-v4.zip: 46499 bytes; SHA-256 a5ae9294d6a9bf388db4cd6e9934e92829242f1e369d40adc60bb0872c07749e
Embedded main.tex SHA-256: 99118ee3abcd9da2c35459b7d7087411e71bfdc671e231f24512ad0f25d69327

These hashes identify bytes at generation; if the delivered PDF is transformed, recalculate its hash and compare renders/text before using the manifest.
