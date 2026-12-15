# Recovered audit pass 1

Original local audit performed before GitHub access was restored. This commit recovers the exact canonical TeX and BibTeX sources (Git blob identities verified against retained local ZIP). Original report follows; its statements about no repository changes were true at the time of audit. The SHA-256 file alongside records actual retained local artifacts, not the old CI artifacts. PDF/ZIP bytes and generated BBL are not uploaded in this recovery commit. Existing repository paper.pdf/submission.zip/SOURCE_COMMIT refer to the previous CI build until rebuilt. No final Hexagon submission or independent specialist review is claimed.

---

# FIKM 10/28 — AMS / Hexagon audit

Date: 16 December 2026. **Decision: INCOMPLETE AUDIT; technically reproducible upload candidate, not final scientific approval.**

## Scope and source identity

Recovered reviewed archive `FIKM-10-28-revised-source.zip` (13 December 2026), SHA-256 `d95d2926e13fb5ee60ed52d6a0b6ae033fd8d2ad346fa120ba83289ad8893261`, and reviewed PDF SHA-256 `509299b761c21c6ed4f4c7f3e061067100b49f8d25de76749a239a400f2657f3`. These match the previously recorded reviewed snapshot. Current GitHub branch `weak-biquandles-preprint` could not be fetched (linked-account error); no current-branch identity or write is asserted. Installed skill read failed; the recovered original skill archive and its 25-item checklist were used instead. AMS author handbook full access was unavailable; the AMS-based house profile, AMS-LaTeX documentation, MathSciNet MSC2020 and official Hexagon guidance were used. Venue preview not yet available.

## Checklist

PASS means passed within the stated scope, not official AMS certification. NOT CHECKED includes partially completed gates.

| ID | Status | Evidence / limit |
|---|---|---|
| M01 | NOT CHECKED | Local title, name, affiliation and ORCID agree with archived PDF and candidate; exact current branch and authenticated form unavailable. |
| M02 | PASS | Title states progress rather than complete solution; abstract preserves result scope, including invertibility and simple spectrum. |
| M03 | PASS | MSC 57K12, 20N02, 16T25, 16S36, 16S85 checked against classification; replacement of 16S35 by more specific skew-polynomial/localization codes is editorial. Categories proposed, not selected in actual form. |
| S01 | PASS | Introduction, six subquestions, contents, definitions, proofs, related-work/scope and provenance. |
| S02 | NOT CHECKED | Definitions and hypotheses inspected; full independent proof verification not completed. |
| S03 | NOT CHECKED | Original FIKM pp. 25–26, 31 checked. Existing distinction between known and new work retained; exhaustive priority search outstanding. |
| T01 | PASS | Consistent amsthm theorem/lemma/proposition/corollary and proof numbering; article class with AMS packages retained. |
| T02 | PASS | Visual and source spot-check of notation and formulas; no identified blocking typographic defect. |
| T03 | PASS | Standard AMS math environments; no need to change to amsart solely for Hexagon. |
| T04 | PASS | Layout retained; no clipping apparent. |
| B01 | PASS | 45 unique citation keys, all used and defined across six TeX files. |
| B02 | NOT CHECKED | All converted to typed BibTeX records, several records independently corrected; all external bibliographic facts not revalidated. |
| B03 | NOT CHECKED | 62 distinct external URL annotations retained; selected DOI/arXiv identities checked, not all live targets. |
| B04 | NOT CHECKED | FIKM problem text, Cohn localization references and selected related results inspected; remaining source-to-claim verification incomplete. |
| B05 | PASS | Fresh amsplain BibTeX generation, no warnings, exact generated bibliography embedded in upload TeX. |
| R01 | NOT CHECKED | Substantial AI-use statement and limitations present; author must confirm actual provenance/human understanding. |
| R02 | N/A | The manuscript presents symbolic proofs, not a computational certificate. No independent Lean verification claimed. |
| C01 | PASS | Canonical sources and actual upload ZIP separately compiled via pdfLaTeX with shell escape disabled. |
| C02 | PASS | Final logs: no warnings, overfull or underfull boxes. |
| P01 | PASS | Overview of all 34 pages inspected; final changed title/MSC and reference pages inspected at readable scale. |
| P02 | PASS (local) | All fonts embedded; 226 internal annotations resolve, 62 distinct external URL strings present; external availability tracked separately under B03. |
| Z01 | PASS (local) | Single main.tex, no external inputs, ZIP integrity, safe filename and size; actual venue acceptance not yet tested. |
| Z02 | PASS | Exact ZIP built separately: 34/34 page text and raster samples identical to canonical AMS build. SHA-256 below. |
| Z03 | NOT CHECKED | No Hexagon preview for this version. |
| Z04 | NOT CHECKED | Author must confirm rights, license and declarations. |

## Bibliography corrections

All 45 original keys preserved. Fresh structured BibTeX; alphabetized numeric amsplain bibliography. Published records enriched where supported: Al-Kaabi et al. (J. Geom. Phys. 198, 105129); Bachiller (J. Knot Theory Ramifications 27(8), 1850055); Budden–Fenn (Fund. Math. 184, 19–29); Castelli–Catino–Stefanelli (J. Algebra Appl. 21(8), 2250154); Ishikawa–Tanaka (Topology Appl. 345, 108832); Lebed–Vendramin (Proc. Edinb. Math. Soc. (2) 62(3), 683–717); Lu–Yan–Zhu (Duke Math. J. 104(1), 1–18); Nelson–Sakurai (J. Knot Theory Ramifications 34(11), 2550048); Palmgren–Vickers (Ann. Pure Appl. Logic 145(3), 314–353); Soloviev (Math. Res. Lett. 7, 577–596); Traldi and Winter article/issue metadata. Cascella–Properzi–Van Antwerpen updated to Mediterr. J. Math. 23(6), 187 (2026), DOI 10.1007/s00009-026-03182-4, preserving arXiv v2. Additional selected records checked. No invented MR/Zbl IDs. Journal abbreviations and full external metadata/redirect checks remain subject to final review.

## Targeted scientific review

* 10A: negative example for split links is credited to known ingredients, not a claim about knots or nonsplit links. No new priority claim.
* 10B: fixed-pair transport argument and injectivity/surjectivity hypotheses inspected. Historical example is explicitly described as the author-manuscript version of Stanovský; final journal text not independently checked. The original problem list calls the question solved, so keep this qualification.
* 10C: primary Cohn monograph Theorem 2.9.16, Proposition 7.5.9(ii) and Lemma 7.11.1 inspected, including screenshots; support the stated localization machinery with the stated hypotheses. This does not certify all hypotheses in the manuscript, finite-dimensional separation, center or representation classification. A dedicated proof audit remains necessary.
* 28A: permutation-table completion, free-group cocycle and finite separating construction reviewed. Distinguish unrestricted skew braces and biquandles from restricted-category constructions. Priority comparison with the recent Jespers et al. and Kim–Lee–Sheikh sources and independent proof review remain incomplete.
* 28B: marked path model does not claim an unmarked model or priority over existing geometric approaches. Audit the covering/gluing, local crossing conventions, peripheral path identification and stabilization in detail before final deposit.
* 28C: explicitly distinguish defined-value preserving maps and domain-reflecting maps; conclusion does not purport to cover all possible partial-biquandle conventions.

## Reference anchors

- FIKM original problem list: https://arxiv.org/pdf/1409.2823v1, pp. 25–26, 31.
- P. M. Cohn, Free Ideal Rings and Localization in General Rings, Cambridge University Press (2006), Thm 2.9.16, Prop 7.5.9(ii), Lemma 7.11.1.
- AMS-LaTeX: https://ctan.org/pkg/amslatex
- MSC2020: https://mathscinet.ams.org/mathscinet/msc/msc2020.html
- Hexagon guidance: https://hexagonmath.org/about
- Cascella et al.: https://doi.org/10.1007/s00009-026-03182-4

## Release manifest

The five mathematical section files are byte-identical to the recovered archive. Main text retained; changes are bibliography, MSC codes and bibliography spacing. No new theorems or claims added. Single-file upload expands the five inputs and embeds generated main.bbl; no separate bibliography, code or auxiliary files need uploading.

| File | Bytes | SHA-256 |
|---|---:|---|
| FIKM-10-28-AMS-candidate.pdf | 602884 | `f58927b43c249f2375f7e9862e8dad75f9a9cf286f620ef43f5163bc7a69d98a` |
| FIKM-10-28-Hexagon-candidate.zip | 45855 | `da498d6c9e8c5f6849bcbbba5396b79ac2409aa18ac455ec7918c1e076ded5db` |
| FIKM-10-28-AMS-source.zip | 54919 | `eced03fa5300ad7fe394c407b94c22d0e4502b1f55c87f587f766d4348aa55e3` |
| FIKM-10-28-Hexagon-metadata.txt | 3235 | `74bcae03fc390c42f13ce62bd679943aa7bf7fc9742ac63c726c7e46c2acc671` |

No publication was submitted and no GitHub files were changed. Before final publication: reconcile exact branch source, complete outstanding bibliography/source and targeted proof checks, verify venue preview and author declarations. Use the single-file candidate for PROCESS only; it is not a completed review certificate.
