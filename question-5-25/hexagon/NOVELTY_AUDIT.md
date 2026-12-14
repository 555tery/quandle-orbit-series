# Result-by-result novelty audit — synchronized 15 December 2026

Current manuscript: [pinned AMS source](https://github.com/555tery/quandle-orbit-series/blob/411587d6ebef3dd32bc4ec9bff699398b98da516/ams-revisions/q525-reviewed/main.tex), blob `64d5d9fcdd9eba1655e88e5491281feed47675ff`. The exact upload has an embedded bibliography; its identity is recorded in [submission metadata](submission-metadata.txt). The following literature comparison retains earlier source findings while updating the statements to the current manuscript. It is not a fresh exhaustive literature search, a certificate of absolute priority or independent peer review.

## Principal results and dependencies

| Statement | Status | Closest source / qualification |
|---|---|---|
| Reductivity iff nilpotency of Inn with shift 1 | Known | BCNW Prop. 3.2; Darné Cor. 2.10. |
| Conjugation orbits and homogeneity | Standard | Basic group actions; LNY Lemmas 5–6 give general orbit-tree regularity. |
| Singleton depth equals cyclic subnormal defect for a single conjugacy class of involutions | Elementary bridge | Classical lower normal closure tower; compare our previous Hexagon 2612.01373v1. No standalone priority claim. Finite 2-group criterion follows from standard subnormal p-subgroup theory. |
| Left s-Engel element in a soluble group of derived length d >= 1, defect <= 1+(s-1)(d-1) (Prop. 2.4) | Candidate elementary quantitative refinement | Gruenberg 1959, Lemma 12, p. 162 gives sd. In each abelian derived factor the images of the generators [u,a] are annihilated after s-1 further commutators. Start with D1 <= K'. The new bound improves the previous s(d-1) estimate by d-2 for d >= 2; d=1 and s=1 are handled directly. No sharpness or exclusive priority claim. |
| Quandle j <= 2d-1 (Cor. 2.5) | Consequence; also follows from known extension principle | For the nontrivial single conjugacy class of LR2 involutions in the stated soluble setting, apply Prop. 2.4 with s=3 and the cyclic defect interpretation. BCNW Prop. 5.21 and Cor. 5.20 give the same bound by counting the first trivial derived quotient separately. Not a new general solvability theorem. |
| Full 3x3 group and local 2-reductivity | Enlargement of old mechanism | NTT 2018/2020, HT 2021; BCNW Prop. 3.7. No novelty claim for group construction alone. |
| Exact Pell parameter sets, orbit sizes and depth | Main candidate for novel theorem | No explicit matching filtration found. NTT's restricted group has a different cubic filtration. |
| Orbit tree of full family | Explicit consequence | LNY 2026 Lemmas 5–6 give general regularity; specific branching counts follow from Pell theorem. |
| Infinite locally finite involutory LR2 quandle not in OS | Derived construction | Direct union of full matrix families, intersection singleton; BCNW already has other nonterminating examples (e.g. 5.17, with a different local index/connectedness). NTT mechanism known. No independent novelty claim. |
| Arbitrary finite coefficient algebra with square-zero-element ideal | Extension of Pell theorem | No matching four-parameter theorem found; the ideal-power and square-free linear independence arguments are elementary. |
| Exact restricted minimum, equality characterization and global bounds | Consequences of the Pell theorem | Restricted to full 3x3 model, not global. BCNW's 16-point example gives a much better small-depth witness. |
| Subnormal defect j+1 in ambient matrix group, centralizer lower bound | Consequences | Classical towers; compare Gruenberg, Kappe–Traustason and Delizia–Moravec–Nicotera. |
| Dimension-two model trivial, cardinality 2^(2 dim J) | Elementary calculation | No independent priority claim; restricted model only. |
| Wreath-product construction and exact profile | Alternative proof from classical ingredients | Finite Cohen groups (2018), reduced free groups and Darné already imply qualitative negative answer; wreath product lower central series classical. |
| Unitriangular family, size mp^(m-1) | Classical construction / external overlap | Donahue 3 Dec 2026 report; Jabłonowski 9 Dec 2026 §10.4, Rem.10.14 uses same adjacent transvections and computes binary class size. Our comment 7129937306 created and last edited 24 Nov 2026. |
| Orbit-count bound i <= m | Known | Darné v1 Prop.6.4, v3 Prop.7.13 (p.39); direct finite proof is included. Equality by explicit finite examples. |
| Retraction = image in G/Z_r(G) | Standard mechanism | Translation-image iteration, Darné Theorem 2.13 and Appendix A; upper central series of UT is classical. |
| Full unitriangular retraction-size formula | Secondary candidate for novel explicit calculation | No matching formula found. Jabłonowski full HTML contains no 'retraction'; Donahue's qualitative conclusion is credited; no exclusive priority. |
| Embedding finite-label NTT group into full model, strict inclusion | Comparison calculation | NTT §2 and Prop.2.4 give normal form; restriction to 3-dimensional ideal gives displayed matrices. |
| Cubic NTT filtration, sizes and depth | Secondary quantitative calculation | NTT Lemma 2.3 and Prop.2.4 supply all group relations. No explicit successive orbit formula located in original paper; elementary threshold analysis, not new group. |

## Sources inspected in the earlier literature audit

- Gruenberg, [The Engel elements of a soluble group](https://doi.org/10.1215/ijm/1255455117) (1959), Lemmas 11–12, pp.161–162. The accessible PDF text includes the proof; screenshot request failed.
- [BCNW v3](https://arxiv.org/html/2004.10227v3), Prop. 3.2, 5.13, Cor. 5.19–5.20, Prop. 5.21, 5.23 and Q5.25. In particular 5.21 already establishes a solvability-length bound.
- [Darné v3](https://arxiv.org/pdf/2205.02480v3), visual page 39 confirms Prop.7.13 and Cor.7.11; older v1 numbering retained for cross-reference.
- [Imamura–Yoshida v2](https://arxiv.org/html/2609.14270v2), 5 Dec 2026, §4 and Theorem 4.16. Relative nilpotency ascent; not an exact retraction enumeration.
- [Jabłonowski v1](https://arxiv.org/html/2612.15233v1), 9 Dec 2026, §10.4, Remark 10.14. Exact binary adjacent-transvection class size; the larger link-invariant target is not identical to our quandle.
- [NTT v1](https://arxiv.org/html/1811.12074), 29 Nov 2018, §2, normal forms and commutators.
- [LNY v1](https://arxiv.org/html/2612.03141v1), 2 Dec 2026, Lemmas 5–6.

Searches covered variants of "Engel involution / subnormal defect / derived length", "unitriangular / quasi-trivial / reduced quandle / retraction / multipermutation", and "Pell / orbit series / normal closure tower". Absence of results in this search is not proof of priority. No category changes in the master indexes. The first 13-page published work is not modified.

## Historical pre-review pass — 13 December 2026 (superseded source)

Reopened BCNW arXiv:2004.10227v3, pp.16–17 (Cor. 5.20, Prop. 5.21, Prop. 5.23 and Question 5.25), and NTT arXiv:1811.12074, pp.6–7 (Lemma 2.3 and Prop. 2.4, including collected form). Rechecked the abstract records of Darné v3, Imamura–Yoshida v2, Jabłonowski v1 and Li–Nasybullov–Yan v1. The NTT comparison now explicitly uses the inverse collected form, so that the factors centralizing X are on the correct side for hXh^{-1}. The strict initial inclusion in the ambient normal closure tower follows from the determinant. No new priority claims; the 20-row audit above remains applicable. Peng's 1976 paper A note on subnormality (Bull. Austral. Math. Soc. 15, 59–64) is an additional related subnormality criterion, not a match for the exact Pell or retraction formulas. Some source page screenshots were unavailable; the corresponding text and other screenshots were accessible. The final status remains provisional pending specialist review.

## Historical response to supplied review — 13 December 2026

The title now highlights Pell-number filtrations and unbounded reductivity indices. Theorem 4.1 proves that the coefficient algebra attaining the restricted minimum at depth at least j0 is uniquely the square-free polynomial algebra on N=2P_(j0-1) variables, up to unital F2-algebra isomorphism; this also identifies the minimizer quandle up to isomorphism within the stated model. The equality argument uses the already proved independent square-free products and equality of dimensions, not an external classification. The general parameter theorem now follows by descent from the universal square-free polynomial algebra on a basis of J; the surjection lifts each allowable parameter and maps each principal orbit term onto its image. These are mathematical refinements prompted by the supplied review, not independent priority claims. Both executable checks are maintained under checks/ and the workflow runs them before pdfLaTeX. The reviewer’s identity and independence are not established by the supplied text; no human expert peer review or formal verification is asserted. The previous submitted Hexagon paper and master result categories are unchanged.

The subsequent typesetting-only correction displays the quotient-algebra formula separately; it does not change any statement or argument. Both mathematical scripts passed in workflow run 49004486289.

## Historical second supplied review — 13 December 2026

The revised source proves the elementary global minimum M(2)=3 by the three-point quandle, states the first eight Pell depth intervals, and records the exact logarithmic identity and triple-logarithmic asymptotic for the restricted minimum. These are elementary examples or deductions, not new independent priority claims. Added historical citations Habegger–Lin (1990) and Inoue (2013); completed DMN (J. Algebra 374, 132–140), linked both Darné versions and the direct archived Donahue PDF. Bibliography now has 20 entries. The same main novelty candidates and limitations remain. No independent professional human review or exhaustive priority check is certified by the supplied review.

## Historical bibliography and layout pass — 13 December 2026 (20-entry version, not current)

The mathematical text, title, contributor and 20 cited works are unchanged. Bibliography entries are alphabetized by author list; DOI strings are kept intact and clickable. The source now uses a separate 10pt bibliography page with 3pt item spacing and ragged-right alignment; the main 11pt A4 layout is unchanged. The source citation-key check found 20 distinct keys, all cited and defined. Local pdfLaTeX compilation twice produced 17 pages with no warnings, underfull or overfull boxes. The rendered pages were visually scanned, and all 32 distinct external URL targets matched the source after normalizing escaped hash signs. Bibliographic metadata was compared with accessible publisher, arXiv and author/institutional records; direct access to some publisher pages and the Hexagon record was unavailable. The older PDF from the conversation had identical extracted text to the prior CI artifact but different bytes; the CI bundle is authoritative for prior build hashes. No priority reassessment or human peer review is claimed.


## Current AMS revision — 15 December 2026

The current 18-page manuscript contains 22 references, including the added references to Grbić–Wu and Liebeck; the earlier Hexagon paper was already cited in the 20-entry version. Proposition 2.4 uses the improved bound above: if D_m is contained in K^(h), its image in K^(h)/K^(h+1) is generated by images of [u,a]; the Engel hypothesis annihilates each such generator under s-1 further applications of the commutator endomorphism. Iteration from D1 <= K' gives D_(1+(s-1)(d-1))=1. For s=2 the paper separately notes the stronger universal defect bound two, and does not claim optimality of Proposition 2.4. Corollary 2.5 is a consequence with the same bound as the BCNW extension argument, rather than an independent priority claim. The previous s(d-1) formulation is historical and does not describe the current proposition. The main novelty candidates remain the exact Pell filtration, restricted extremal theorem and secondary exact counts. This synchronization checks the current statements against the source and does not constitute a new external priority search or human proof review. See [submission metadata](submission-metadata.txt) for the artifact identities; the older 20-reference build descriptions above are historical.
