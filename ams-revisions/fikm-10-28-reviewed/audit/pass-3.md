# Recovered audit pass 3

Original local audit performed before GitHub access was restored. This commit recovers the exact canonical TeX and BibTeX sources (Git blob identities verified against retained local ZIP). Original report follows; its statements about no repository changes were true at the time of audit. The SHA-256 file alongside records actual retained local artifacts, not the old CI artifacts. PDF/ZIP bytes and generated BBL are not uploaded in this recovery commit. Existing repository paper.pdf/submission.zip/SOURCE_COMMIT refer to the previous CI build until rebuilt. No final Hexagon submission or independent specialist review is claimed.

---

# FIKM 10/28 — AMS / Hexagon audit, pass 3

16 December 2026. **INCOMPLETE AUDIT; locally reproducible technical upload candidate.** v3 is a local audit revision, not a deposited Hexagon version. The installed skill still fails to load; the saved skill archive and its references/checklist.md were read. Current branch comparison failed (linked GitHub account error); no repository changes made.

## Identity and correction of the earlier manifest

The actual v2 PDF at `/mnt/data/FIKM-10-28-AMS-v2.pdf` was 586143 bytes, SHA-256 `d191b825c1032ff34e75d66ef6f2e61acaa8a5c7ea9af8c285b61ccf838f5802`, whereas the v2 report recorded the local build's 487789-byte PDF, SHA-256 `31165b35e337731e18d8050302dd6e787bfcce8116169dfa0ab2106a0d425bcd`. Direct comparison with `/tmp/fikmaudit/main.pdf` showed equal extracted text, identical rasters at 72 dpi on all 35 pages, and equal per-page link counts. This is an artifact-identity documentation defect, not evidence of altered mathematical content. The v2 canonical source and upload ZIP hashes matched the preceding manifest. No historical file overwritten. For this pass, checksums were computed from the release files after writing them.

## New bibliography checks and changes

- FennQ: published title and J. Knot Theory Ramifications 17 (2008), no. 3, 279–304, DOI 10.1142/S0218216508006087. Preserve arXiv:math/0506393v2 for Lemma 2.2. DOI/title verified through bibliographic listing https://openurl.ebsco.com/results?bquery=AU+Fenn%2C+Roger ; pages corroborated by author coauthored paper's bibliography https://da.lib.kobe-u.ac.jp/da/kernel/E0042664/E0042664.pdf ; arXiv metadata and actual PDF https://arxiv.org/abs/math/0506393v2 and https://arxiv.org/pdf/math/0506393v2 inspected. Direct DOI redirect and screenshot request failed; no assertion that publisher PDF was inspected. Fenn's Lemma 2.2 explicitly defines Q=(1-A)(1-D), with D=1-(A,B) in the preceding formula; the attribution on p. 6 is correct. Only the citation locator in problem10c.tex changed; no mathematical statement changed.
- bns22: issue 7 confirmed by publisher https://www.sciencedirect.com/science/article/abs/pii/S0022404921002772 and institutional record https://sciact.math.nsc.ru/public/article/2291.
- BSS19: issue 8 confirmed by institutional record https://sciact.math.nsc.ru/public/article/1941/en and AMS publication URL. The separate names Mahender Singh and Manpreet Singh are preserved.
- BavulaGWA: no. 1 in both the original and translation confirmed by Math-Net.Ru https://www.mathnet.ru/eng/aa300 .
- Existing post24, IT and kls25 metadata cross-checked against publisher records https://www.sciencedirect.com/science/article/pii/S0393044024000305 , https://www.sciencedirect.com/science/article/pii/S0166864124000178 , https://www.sciencedirect.com/science/article/pii/S0166864125001567 . No change required. Orza remains identified by https://arxiv.org/abs/2002.12131 ; no journal publication established in this search.
- kls25 full Section 4 still inaccessible. Publisher abstract and outline confirm that free dibiquandles are constructed; this does not establish whether their explicit free model overlaps with our associated-quandle basis. The existing attribution and scope qualification remain appropriate pending that comparison.

## 28B: targeted audit, Lemma 6.2 (problem28b.tex lines 74–83)

Winter, Theorem 25, printed p. 17 of arXiv:1509.01174v1, was checked from the text and page image https://arxiv.org/pdf/1509.01174. It gives the diagrammatic group/quandle presentation for the collapsed-top exterior of a virtual link. It does not directly assert our locally finite lifted version, so the present lemma is not justified merely by quoting Winter.

The infinite step uses compatible CW structures, with the top subcomplex collapsed to a common apex. Each compact image of a path or homotopy in a CW complex is contained in a finite subcomplex; the finite-block unions contain the apex. Intersections of new blocks with a finite union are assembled from seams joined at the apex; in the asserted local model the empty seams are contractible, punctured seams carry the meridian generator. Van Kampen then adds no sheet-cycle generator, and the infinite group presentation follows as a filtered colimit of the finite ones. For relative paths, let H=pi1(W,o) and choose a reference path x in each peripheral piece. Every relative path equals a reference followed by a based loop. Comparing references along a peripheral boundary path expresses the equality by seam transfers and local meridian stabilizers. A closed-component longitudinal relation is precisely the product of its transfers, whereas a line component has no closing transfer. The resulting relations x m_x=x, b=d, a m_b=c correspond to the translation action of the presented quandle C. This establishes the logic of the passage from the local relative-path presentation to C, not just the group-level presentation. The remaining local claim is the signed understrand transfer for the exact normal-side convention in the lifted crossing (including the reference-path choices), which should be verified directly with a labeled crossing or a complete local geometric proof. No counterexample established; no independent specialist verification claimed. The stabilization argument uses contractible blocks and contractible attaching subcomplexes, so CW cofibration permits a relative strong deformation retraction; equivariant choices can be transported through the freely indexed sheets. This is compatible with the stated limitation about monodromy along loops of moves. No mathematical edit made to Section 6.

## Venue rules

Official https://hexagonmath.org/about retrieved 16 December 2026: pdfLaTeX sources, ORCID-linked contributors, 100 MiB ZIP and 250 MiB expanded combined limit, AI systems cannot be contributors, license and contributor rights confirmations. Single-file upload satisfies verified local engine and size constraints. No venue acceptance or account-specific eligibility claimed; the authenticated form is not inspected.

## Current checklist (25 gates)

| ID | Status | Evidence / limit |
|---|---|---|
| M01 | NOT CHECKED | Local title/author/affiliation/ORCID consistent with previous candidate; current branch and authenticated form unavailable. |
| M02 | PASS | Title and abstract appropriately qualified; no new result claims added. |
| M03 | PASS | Previously checked MSC 57K12, 20N02, 16T25, 16S36, 16S85 unchanged. Actual venue choices not confirmed. |
| S01 | PASS | Structure, six subquestions, definitions, proofs, scope, provenance retained. |
| S02 | NOT CHECKED | Targeted symbolic checks of 10B, 10C, 28A and 28C; no specific defect identified in these checks. 28B finite-block and relative-path arguments further checked; independent verification of the full local crossing convention remains outstanding. |
| S03 | NOT CHECKED | Original FIKM problems checked in pass 1; JLP26 and Nikonov comparisons checked further. Full Kim–Lee–Sheikh §4 unavailable, exhaustive priority search incomplete. |
| T01 | PASS | Consistent AMS theorem styles and numbering. |
| T02 | PASS | No identified blocking notation/formula layout defect; body renders identical to previous audited version. |
| T03 | PASS | AMS math packages, article class accepted by house style. |
| T04 | PASS | 35 pages, readable bibliography at body font size, no orphan single-entry page. |
| B01 | PASS | 45 unique citation keys, all cited, no undefined or unused keys. |
| B02 | NOT CHECKED | Four additional records corrected (FennQ, bns22, BSS19, BavulaGWA); not all 45 records independently revalidated. BavulaQWA final issue/volume remains unconfirmed. |
| B03 | NOT CHECKED | 72 distinct URI links encoded, 226 named internal destinations resolve; not all external URLs opened/verified live. |
| B04 | NOT CHECKED | Cohn, JLP26 and Nikonov examined previously; Fenn Lemma 2.2 and Winter Theorem 25 checked this pass; not all 45 source-to-claim links independently verified. |
| B05 | PASS | Fresh amsplain generation, 45 entries, zero final BibTeX warnings; generated bibliography embedded exactly. |
| R01 | NOT CHECKED | AI-use statement retained; author must verify provenance, actual human review and declarations. |
| R02 | N/A | Symbolic proofs rather than computational certificate; no Lean verification claimed. |
| C01 | PASS | Canonical sources and single-file upload independently compiled with pdfLaTeX and shell escape disabled. |
| C02 | PASS | Final logs contain no Warning, Overfull or Underfull diagnostics. |
| P01 | PASS | 32 of 35 pages raster-identical to v2; changed pages 6, 33, 34 inspected at readable scale. |
| P02 | PASS (local) | Fonts embedded; 226 internal annotations resolve; 72 distinct external link strings. |
| Z01 | PASS (local) | Upload ZIP only main.tex with expanded inputs and embedded bibliography; CRC passes. Actual venue acceptance not tested for this work. |
| Z02 | PASS | Both canonical and upload builds: identical extracted text and raster samples on all 35 pages. Actual v3 release bytes recorded below; v2 PDF hash discrepancy separately identified. |
| Z03 | NOT CHECKED | No platform-generated Hexagon preview. |
| Z04 | NOT CHECKED | Author confirmation of rights, license and submission declarations outstanding. |

14 PASS, 10 NOT CHECKED, 1 N/A. External bibliography/source-to-claim checks remain incomplete; no scoring of mathematical correctness. Existing structural/typographic gates were retained after regression comparison, rather than claiming an independent new complete proof review.

## Build and artifacts

Canonical build: pdfLaTeX (no shell escape), fresh BibTeX via `/usr/bin/bibtex.original` using amsplain, three further pdfLaTeX runs. Upload build: independent four pdfLaTeX runs from the single expanded TeX file with exact generated bibliography. 35 pages each; equal extracted text and page rasters at 1.2x for all pages. Changes against v2 restricted to pp. 6, 33, 34, all viewed at readable scale. 45 defined and cited unique keys; no duplicate, unused or undefined keys. Final logs no warnings, overfull/underfull boxes or errors. Embedded fonts; 226/226 internal named destinations resolve; 72 unique external URI strings (not 72 verified live targets). Both ZIP CRC tests passed. Five source section files: four unchanged; problem10c.tex only has the Fenn citation locator adjusted; main.tex unchanged. No unsupported files inside upload ZIP.

FIKM-10-28-AMS-v3.pdf: 487964 bytes; SHA-256 aaed0c6e258717068439f4e4b4fd9e58f017106171adc4c8f9e713ea47efee2e
FIKM-10-28-AMS-v3-source.zip: 55484 bytes; SHA-256 45cf51f40e0077582dbd1b816674487a65cced96c199a761292fd78520b76626
FIKM-10-28-Hexagon-v3.zip: 46120 bytes; SHA-256 9ae25184f3acb9d2fdd940f2937b3b9f05506f1e46ae4977864481e039016527
FIKM-10-28-Hexagon-metadata-v3.txt: 3908 bytes; SHA-256 d5758e05b904428dee666789678b4ce2ef279416264486067926f955be705932
Embedded main.tex SHA-256: 8f5a7f462d8057f8a3c29b88a3f0fdc448042734986125da987e41880fab874e

**Outstanding:** full bibliography and link resolution; full KLS §4; complete geometry and scientific checks; GitHub branch comparison; author declarations and platform preview. Not a certification of scientific correctness or official AMS approval.
