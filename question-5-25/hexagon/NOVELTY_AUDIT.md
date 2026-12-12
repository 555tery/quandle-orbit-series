# Result-by-result novelty audit — revised 13 December 2026

Audited source: [post-review source revision](https://github.com/555tery/quandle-orbit-series/blob/cc93a371137a41654a0728a4d2c6e7aa4110ceb1/question-5-25/hexagon/main.tex), blob `e881d8896ac242116ed492e9812601f57d4c4053`. Earlier audit observations were made against the 16-page revision 61af040b04491c365770acb0896be604b5aa438f and subsequently checked against the revised source. This is a literature comparison, not a certificate of absolute priority or independent peer review.

## Principal results and dependencies

| Statement | Status | Closest source / qualification |
|---|---|---|
| Reductivity iff nilpotency of Inn with shift 1 | Known | BCNW Prop. 3.2; Darné Cor. 2.10. |
| Conjugation orbits and homogeneity | Standard | Basic group actions; LNY Lemmas 5–6 give general orbit-tree regularity. |
| Singleton depth equals cyclic subnormal defect for a single conjugacy class of involutions | Elementary bridge | Classical lower normal closure tower; compare our previous Hexagon 2612.01373v1. No standalone priority claim. Finite 2-group criterion follows from standard subnormal p-subgroup theory. |
| Left s-Engel element in soluble group, defect <= s(d-1) | Elementary quantitative refinement | Gruenberg 1959, Lemma 12, p. 162 already gives sd; proof explicitly adds k+(t-1)k. First derived factor gives the refinement; no optimality claim. |
| Quandle j <= 3(d-1) | Consequence; not best general bound | BCNW Prop. 5.21 and Cor. 5.20 / extension argument give j <= 2d-1 for the present conjugacy-subset setting. |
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

## Newly inspected sources

- Gruenberg, [The Engel elements of a soluble group](https://doi.org/10.1215/ijm/1255455117) (1959), Lemmas 11–12, pp.161–162. The accessible PDF text includes the proof; screenshot request failed.
- [BCNW v3](https://arxiv.org/html/2004.10227v3), Prop. 3.2, 5.13, Cor. 5.19–5.20, Prop. 5.21, 5.23 and Q5.25. In particular 5.21 already establishes a solvability-length bound.
- [Darné v3](https://arxiv.org/pdf/2205.02480v3), visual page 39 confirms Prop.7.13 and Cor.7.11; older v1 numbering retained for cross-reference.
- [Imamura–Yoshida v2](https://arxiv.org/html/2609.14270v2), 5 Dec 2026, §4 and Theorem 4.16. Relative nilpotency ascent; not an exact retraction enumeration.
- [Jabłonowski v1](https://arxiv.org/html/2612.15233v1), 9 Dec 2026, §10.4, Remark 10.14. Exact binary adjacent-transvection class size; the larger link-invariant target is not identical to our quandle.
- [NTT v1](https://arxiv.org/html/1811.12074), 29 Nov 2018, §2, normal forms and commutators.
- [LNY v1](https://arxiv.org/html/2612.03141v1), 2 Dec 2026, Lemmas 5–6.

Searches covered variants of "Engel involution / subnormal defect / derived length", "unitriangular / quasi-trivial / reduced quandle / retraction / multipermutation", and "Pell / orbit series / normal closure tower". Absence of results in this search is not proof of priority. No category changes in the master indexes. The first 13-page published work is not modified.

## Final pre-review pass — 13 December 2026

Reopened BCNW arXiv:2004.10227v3, pp.16–17 (Cor. 5.20, Prop. 5.21, Prop. 5.23 and Question 5.25), and NTT arXiv:1811.12074, pp.6–7 (Lemma 2.3 and Prop. 2.4, including collected form). Rechecked the abstract records of Darné v3, Imamura–Yoshida v2, Jabłonowski v1 and Li–Nasybullov–Yan v1. The NTT comparison now explicitly uses the inverse collected form, so that the factors centralizing X are on the correct side for hXh^{-1}. The strict initial inclusion in the ambient normal closure tower follows from the determinant. No new priority claims; the 20-row audit above remains applicable. Peng's 1976 paper A note on subnormality (Bull. Austral. Math. Soc. 15, 59–64) is an additional related subnormality criterion, not a match for the exact Pell or retraction formulas. Some source page screenshots were unavailable; the corresponding text and other screenshots were accessible. The final status remains provisional pending specialist review.

## Response to supplied review — 13 December 2026

The title now highlights Pell-number filtrations and unbounded reductivity indices. Theorem 4.1 proves that the coefficient algebra attaining the restricted minimum at depth at least j0 is uniquely the square-free polynomial algebra on N=2P_(j0-1) variables, up to unital F2-algebra isomorphism; this also identifies the minimizer quandle up to isomorphism within the stated model. The equality argument uses the already proved independent square-free products and equality of dimensions, not an external classification. The general parameter theorem now follows by descent from the universal square-free polynomial algebra on a basis of J; the surjection lifts each allowable parameter and maps each principal orbit term onto its image. These are mathematical refinements prompted by the supplied review, not independent priority claims. Both executable checks are maintained under checks/ and the workflow runs them before pdfLaTeX. The reviewer’s identity and independence are not established by the supplied text; no human expert peer review or formal verification is asserted. The previous submitted Hexagon paper and master result categories are unchanged.

The subsequent typesetting-only correction displays the quotient-algebra formula separately; it does not change any statement or argument. Both mathematical scripts passed in workflow run 49004486289.

## Second supplied review — 13 December 2026

The revised source proves the elementary global minimum M(2)=3 by the three-point quandle, states the first eight Pell depth intervals, and records the exact logarithmic identity and triple-logarithmic asymptotic for the restricted minimum. These are elementary examples or deductions, not new independent priority claims. Added historical citations Habegger–Lin (1990) and Inoue (2013); completed DMN (J. Algebra 374, 132–140), linked both Darné versions and the direct archived Donahue PDF. Bibliography now has 20 entries. The same main novelty candidates and limitations remain. No independent professional human review or exhaustive priority check is certified by the supplied review.

## Bibliography and layout pass — 13 December 2026

The mathematical text, title, contributor and 20 cited works are unchanged. Bibliography entries are alphabetized by author list; DOI strings are kept intact and clickable. The source now uses a separate 10pt bibliography page with 3pt item spacing and ragged-right alignment; the main 11pt A4 layout is unchanged. The source citation-key check found 20 distinct keys, all cited and defined. Local pdfLaTeX compilation twice produced 17 pages with no warnings, underfull or overfull boxes. The rendered pages were visually scanned, and all 32 distinct external URL targets matched the source after normalizing escaped hash signs. Bibliographic metadata was compared with accessible publisher, arXiv and author/institutional records; direct access to some publisher pages and the Hexagon record was unavailable. The older PDF from the conversation had identical extracted text to the prior CI artifact but different bytes; the CI bundle is authoritative for prior build hashes. No priority reassessment or human peer review is claimed.
