# Source audit and proof checklist — 13 December 2026

Working draft, not a priority certification. Related research: #64, comments 7658110771 and 7658198105.

## Verified primary sources

- Fenn–Jordan-Santana–Kauffman (2004), *Biquandles and virtual links*, Topology Appl. 145, 157–175, DOI [10.1016/j.topol.2004.06.008](https://doi.org/10.1016/j.topol.2004.06.008). Publisher PDF text inspected: Def. 2.1 requires a permutation and braid relation; Def. 4.2 explicitly defines weak biracks by surjective local maps; Def. 4.8 requires both fixed-pair projections to be onto and explicitly asks whether weak and strong coincide. Screenshot retrieval from this publisher failed; text extraction and independent article copies agree.
- Stanovský (2006), *On axioms of biquandles*, J. Knot Theory Ramifications 15, 931–933, DOI [10.1142/S021821650600483X](https://doi.org/10.1142/S021821650600483X). [Author's PDF](https://www.karlin.mff.cuni.cz/~stanovsk/math/biquandle.pdf) linked from [his publication list](https://www.karlin.mff.cuni.cz/~stanovsk/publications.htm). Actual page images 1 and 3 inspected. On p.1 switch is explicitly a permutation and S(x,y)=(x∘y,y*x). On p.3 weak birack means a switch with both translation families surjective; the displayed example a∘b=(1−p)a+pb, a*b=b gives S(a,b)=((1−p)a+pb,a). For h≠0 with ph=0, S(a,b+h)=S(a,b). This is an actual mathematical failure of the stated formula in the available manuscript. The typeset publisher PDF was not obtained; do not assert identical wording or formulas in that edition yet. The paper's separate proof of equivalence of the two strong RI identities is unaffected.
- Fenn–Ilyutko–Kauffman–Manturov (2014), [arXiv:1409.2823v1](https://arxiv.org/abs/1409.2823), page images 13, 25 and 31 inspected. Axiom 1 provides fixed pairs covering the second coordinate, axiom 2 inverse switches, axiom 3 surjective translations, axiom 4 braid equation. The one-sided strengthening is essential to the exact source mapping. Problem 10 refers to [208] for non-strong weak biquandles. Problem 28 is not explicitly restricted to strong objects. No conclusion about Problem 10's link-classification question follows.

## Comparison with nearby literature

- Lebed–Vendramin (2017), [arXiv:1509.07067](https://arxiv.org/abs/1509.07067): Reidemeister-I compatibility results work with local non-degeneracy already assumed. Check exact lemma hypotheses in a full follow-up.
- Jedlička–Pilitowska, *Diagonals of solutions of the Yang–Baxter equation*, [DOI 10.1515/forum-2024-0409](https://doi.org/10.1515/forum-2024-0409): nearby global-bijectivity result starts from bijective local translations. Our implication from mere surjectivity plus global injectivity and fixed-pair coverage is different; a complete independent comparison of the full text remains desirable.
- Winter, *Virtual links in arbitrary dimensions*: terminology may drop inverse-operation axioms altogether; do not conflate this with the historical FJK definition.
- Targeted searches on 13 December for the exact paper title, weak/strong biquandles, corrections to Stanovský, weak biracks with surjective translations, and fixed-point criteria returned the above sources, but no matching earlier theorem or correction. This is a preliminary result, not a comprehensive citation survey. Several nearby papers use 'injective solution' for injectivity of the canonical map to the structure group, not of the braid map; distinguish carefully.

## Proof checks

1. Compute both braid words on (a,b,z) with (a,b) fixed. The equality forces (rho_y(a),rho_z(b)) fixed, where y=lambda_b(z).
2. Surjectivity of one fixed-pair projection plus a surjective local family gives coverage of the other projection. No finiteness or choice of a global section is needed.
3. Two fixed pairs (a,b),(a,c): choose z with lambda_b(z)=c. The transport lemma and injectivity give b=c. Coordinate reversal handles the other projection.
4. Fixed graph k: rho_z(b)=k(rho_{lambda_b(z)}(k^{-1}(b))). Equal first coordinates for a fixed b force equal second coordinates, so global injectivity gives local injectivity. Opposite solution gives the right family.
5. For arbitrary output (y,w), define b=k rho_y^{-1} k^{-1}(w), z=lambda_b^{-1}(y). The transport identity verifies R(b,z)=(y,w). This strengthens the original comment by deriving global surjectivity directly.
6. Historical morphisms preserve all unique division operations, the inverse switch and kink. No weak-total distinction survives.
7. The Prüfer example really is a globally surjective braid map with surjective translations and fixed diagonal; its failure of global injectivity is essential. The identity map on a set with more than one element shows local surjectivity cannot be dropped wholesale.
8. Finite case is immediate from surjectivity; substantive case is infinite. No claim for arbitrary weak biracks without RI or multivalued partial switches.

## Next checks before public submission

- Obtain the final journal version of Stanovský (or author confirmation) and check for corrections, version differences and citations.
- Expand backward/forward citation comparison, including the complete text of the two modern related papers.
- Independently review and preferably formalize the fixed-pair transport proof. No Lean certificate or kernel run exists yet for this draft.
- Compile and visually inspect the LaTeX manuscript; verify bibliographic metadata and author details.
- Keep Problem 28 constructions outside this note. Update the main index only after a separate evidence/priority audit; no main-branch change in this pass.
