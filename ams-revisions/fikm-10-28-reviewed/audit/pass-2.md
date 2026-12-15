# Recovered audit pass 2

Original local audit performed before GitHub access was restored. This commit recovers the exact canonical TeX and BibTeX sources (Git blob identities verified against retained local ZIP). Original report follows; its statements about no repository changes were true at the time of audit. The SHA-256 file alongside records actual retained local artifacts, not the old CI artifacts. PDF/ZIP bytes and generated BBL are not uploaded in this recovery commit. Existing repository paper.pdf/submission.zip/SOURCE_COMMIT refer to the previous CI build until rebuilt. No final Hexagon submission or independent specialist review is claimed.

---

# FIKM 10/28 — AMS / Hexagon audit, pass 2

16 December 2026. **Decision: INCOMPLETE AUDIT; locally reproducible technical upload candidate.** `v2` in the local filenames denotes audit pass 2, not a published Hexagon version.

## Scope and identity

Input: previous AMS candidate source archive `FIKM-10-28-AMS-source.zip`, SHA-256 `eced03fa5300ad7fe394c407b94c22d0e4502b1f55c87f587f766d4348aa55e3`. Its five problem-specific TeX files are unchanged. The current branch `weak-biquandles-preprint` remains unavailable because the GitHub connector rejected the linked account. No repository change or branch identity is claimed. Installed AMS skill read still fails; the original archived skill's 25 gates remain the audit framework. No independent human specialist review, official AMS approval or exhaustive novelty certification is claimed.

## Checklist

PASS refers to local evidence and the scope stated. NOT CHECKED includes partially completed gates; a technically sound upload is not the same as complete scientific and editorial verification.

| ID | Status | Evidence / limit |
|---|---|---|
| M01 | NOT CHECKED | Local title/author/affiliation/ORCID consistent with previous candidate; current branch and authenticated form unavailable. |
| M02 | PASS | Title and abstract appropriately qualified; no new result claims added. |
| M03 | PASS | Previously checked MSC 57K12, 20N02, 16T25, 16S36, 16S85 unchanged. Actual venue choices not confirmed. |
| S01 | PASS | Structure, six subquestions, definitions, proofs, scope, provenance retained. |
| S02 | NOT CHECKED | Targeted symbolic checks of 10B, 10C, 28A and 28C; no specific defect identified in these checks. 28B local geometric identification requires specialist review. |
| S03 | NOT CHECKED | Original FIKM problems checked in pass 1; JLP26 and Nikonov comparisons checked further. Full Kim–Lee–Sheikh §4 unavailable, exhaustive priority search incomplete. |
| T01 | PASS | Consistent AMS theorem styles and numbering. |
| T02 | PASS | No identified blocking notation/formula layout defect; body renders identical to previous audited version. |
| T03 | PASS | AMS math packages, article class accepted by house style. |
| T04 | PASS | 35 pages, readable bibliography at body font size, no orphan single-entry page. |
| B01 | PASS | 45 unique citation keys, all cited, no undefined or unused keys. |
| B02 | NOT CHECKED | Eleven records enriched this pass; remaining records not all independently revalidated; Bavula issue/volume unconfirmed. |
| B03 | NOT CHECKED | 71 distinct URI links encoded, 226 named internal destinations resolve; not all external URLs opened/verified live. |
| B04 | NOT CHECKED | Cohn, JLP26 and Nikonov key dependencies examined; not all 45 source-to-claim links independently verified. |
| B05 | PASS | Fresh amsplain generation, 45 entries, zero BibTeX warnings, generated bibliography embedded exactly. |
| R01 | NOT CHECKED | AI-use statement retained; author must verify provenance, actual human review and declarations. |
| R02 | N/A | Symbolic proofs rather than computational certificate; no Lean verification claimed. |
| C01 | PASS | Canonical sources and single-file upload independently compiled with pdfLaTeX and shell escape disabled. |
| C02 | PASS | Final logs contain no Warning, Overfull or Underfull diagnostics. |
| P01 | PASS | All 32 body page rasters identical to preceding candidate; bibliography pages 33–35 visually inspected at readable scale. |
| P02 | PASS (local) | Fonts embedded; 226 internal annotations resolve; 71 distinct external link strings. |
| Z01 | PASS (local) | Upload ZIP only main.tex with expanded inputs and embedded bibliography; CRC passes. Actual venue acceptance not tested for this work. |
| Z02 | PASS | Both canonical and upload builds: identical extracted text and raster samples on all 35 pages. |
| Z03 | NOT CHECKED | No platform-generated Hexagon preview. |
| Z04 | NOT CHECKED | Author confirmation of rights, license and submission declarations outstanding. |

## Bibliography — this pass

45 citation keys retained. Changes in 11 records:

| Key | Correction | Evidence / remaining qualification |
|---|---|---|
| Ashihara14 | Issue 1; DOI 10.1142/S0218216514500011 | Publisher bibliographic preview. |
| BKK | Published version, Mosc. Math. J. 7(2), 209–218 (2007); DOI 10.17323/1609-4514-2007-7-2-209-218 | https://www.mathnet.ru/eng/mmj279 ; arXiv v2 preserved. |
| FennTuraev | J. Geom. Phys. 57(5), 1313–1324 (2007); DOI 10.1016/j.geomphys.2006.10.002 | Publisher record; original preprint link retained. |
| HW | Comm. Algebra 42(5), 2156–2162 (2014); DOI 10.1080/00927872.2012.758266 | Publisher TOC and https://sites.pitt.edu/~lhwang/Publication.html ; arXiv v2 retained. |
| BFHyperbolic | J. Knot Theory Ramifications 17(3), 305–314 (2008); DOI 10.1142/S0218216508006099 | https://eurekamag.com/research/067/697/067697832.php ; bibliographic listing confirms pages, distinguish part I (279–304). |
| BavulaQWA | Added journal DOI 10.1142/S0219498826502488 | Publisher proof indexed at https://www.researchgate.net/publication/391298066_Classifications_of_prime_ideals_and_simple_modules_of_the_quantum_Weyl_algebra_A1q_q_is_a_root_of_unity ; original 2023 preprint remains cited; final volume/issue not verified. |
| DGO96 | Added DOI 10.1006/jabr.1996.0270 | Author copy plus bibliographic index; direct DOI redirect not independently opened. |
| KVV12 | Issue 1–2; DOI 10.1007/s11045-010-0122-3 | Institutional record https://cris.bgu.ac.il/en/publications/noncommutative-rational-functions-their-difference-differential-c-2/ . |
| Traldi | DOI 10.1142/S0218216521500486 | Publisher bibliographic preview. |
| Stanovsky | Issue 7 | https://www.karlin.mff.cuni.cz/~stanovsk/publications.htm ; final article text not verified; objection in paper remains restricted to public author manuscript. |
| CPVA | DOI field structured | Existing verified DOI and arXiv link retained. |

Cohn monograph DOI confirmed by Cambridge University Press: https://doi.org/10.1017/CBO9780511542794 . All prior pass corrections retained. No invented issue, volume, MR or Zbl number. The 11 edited records are not a claim that all other records are wrong or that all 45 have been externally verified.

## Targeted scientific audit

**10A.** Coproduct of split-link semiarc presentations; component chirality distinguishes mixed and uniform handedness under global mirror symmetry. The obstruction is attributed to Traldi and Ishikawa. No implication for one-component or nonsplit links.

**10B.** Fixed-pair transport follows by the two braid words. One surjective fixed-pair projection forces the other via a surjective translation; injectivity gives uniqueness on both sides. The transport identity then gives injectivity of translations and an explicit inverse switch. The Prüfer example's kernel shows the author manuscript's proposed switch is not injective. No claim about the inaccessible final typeset version. No specific algebraic defect located.

**10C.** Cohn, Free Ideal Rings and Localization in General Rings, Thm 2.9.16, Prop 7.5.9(ii), Lemma 7.11.1, checked against the original pages. The free algebra is a fir; denominator atoms are checked by x-degree and coprime polynomial coefficients; their factorizations are inverted by the localization. Total inertia supplies the honesty step for the series embedding; the localization criterion yields injectivity. Scalar extension handles fields where the chosen constant is unavailable. The downstream domain, scalar center, left/right non-Noetherianity and word problem arguments were checked. For finite-dimensional separation, periodic diagonal parameters and invertibility/nonvanishing open conditions yield a separating irreducible cyclic block representation; descent uses the radical of the finite-dimensional image. No specific failure identified. This is a targeted symbolic review rather than a formal or independent human verification of every representation theorem.

**28A.** Checked partial permutation-table completions, diagonal bijections, the free-group cocycle via a local bijection of Cayley trees, the universal property (including inverse steps), and finite brace quotients. The finite-index lambda kernel maps to a finite-index additive subgroup; a characteristic finite-index subgroup of that free group yields simultaneous finite quotients of the two laws and separates nonidentity words. No specific defect identified. JLP26 v2, https://arxiv.org/html/2606.27056v2 , Question 3.9 and Theorem 5.4: distinguish unrestricted free skew braces from the right-nilpotent class; do not claim the earlier theorem addresses the unrestricted class. Kim–Lee–Sheikh, DOI 10.1016/j.topol.2025.109358, construct free dibiquandles; full §4 was unavailable, so direct overlap of explicit models and priority remains open. Existing attribution and qualifications retained.

**28B.** Checked sheet consistency e_a∘e_d=e_b∘e_c, the unfolding map, kink inverse and inverse universal maps, meridian marking and operations. The proposed relative-path identification requires the local crossing Wirtinger and peripheral path calculation, not merely equality of group presentations. The text supplies a symbolic argument via local blocks, finite subcomplexes and peripheral transfers; an independent topological check of those local conventions and stabilization remains outstanding. A labeled crossing diagram would make this check easier. Nikonov, https://arxiv.org/abs/2504.18836v1 , Theorem 22: earlier invariant probe-colouring representation acknowledged; the article claims a different marked construction, not an unmarked original-exterior model or first solution of the geometric question. No specific counterexample established here.

**28C.** Minimal graph of a kink permutation, both braid domains, morphism universal property, completion, and domain-reflecting obstruction checked. Explicit chosen category is essential. No specific defect identified.

## Release manifest

Five problem files unchanged byte-for-byte. Main file differs only in bibliography typography. The 32 body pages match the previous candidate exactly in raster samples. Fresh bibliography expanded from two compact pages to three at normal font size, without squeezing. Final PDFs compiled from canonical and upload sources have identical extracted text and rendered samples, 35/35 pages. SHA-256 identifies bytes; pdfLaTeX build metadata may differ across runs.

| File | Bytes | SHA-256 |
|---|---:|---|
| FIKM-10-28-AMS-v2.pdf | 487789 | `31165b35e337731e18d8050302dd6e787bfcce8116169dfa0ab2106a0d425bcd` |
| FIKM-10-28-AMS-v2-source.zip | 55397 | `9ec952fedc64fb13b750f6356fc51d95cc716bc47d06e9728609b58043bfb293` |
| FIKM-10-28-Hexagon-v2.zip | 46076 | `1bbb4e3d25862aedb0fb77708ddcdf8446cdb732a712f68d09a24f8bc5ab6b74` |
| FIKM-10-28-Hexagon-metadata-v2.txt | 3413 | `8fb86984ca0338f6c7f49b0e02dfaaaa6c41550a4e5564dc102c026a2c7da9a6` |

**Outstanding:** current branch identity; remaining bibliographic metadata and live target checks; full §4 comparison and geometric verification; venue preview; truthful author declarations. No publication performed and no GitHub write made. Use the local single-file archive for PROCESS only if proceeding to preview.
