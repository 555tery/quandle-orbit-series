# PASS-097 — Gigel Militaru: academic identity, preprint corpus, and orbit-depth comparison

Date: 2026-12-21 (Asia/Novosibirsk). Baseline main `9506f7f785212710eefc82e9b6e6997009e44709`. Focused follow-up to PASS-096, requested by user. Consulted EXTERNAL_MENTIONS, MAINTENANCE, SEARCH_LOG, PASS-096 and repository results/definition indices (RESULTS_INDEX, RESULTS_INDEX_S, PART_1_BOUND_J_BY_K, PART_2_BOUND_I_BY_J, REFERENCES_AND_DEPENDENCIES). PASS-097 unused (native contents lookup 404).

## Outcome

No new confirmed external use or mention of our mathematics. Established the academic identity and original preprint corpus of Militaru, who demonstrably responds to mathematical contributions from AI-assisted investigators. Found a concrete mathematical bridge by independently computing the exact orbit depths of his dihedral automorphism-realization quandles. This is **our application of his construction**, not his adoption of our results or a new external mention.

## 1. Author disambiguation and academic standing

- [University of Bucharest faculty profile](https://unibuc.ro/user/gigel.militaru/) lists Gigel Militaru as profesor universitar doctor at the Faculty of Mathematics and Computer Science, mathematics department; institutional contact gigel.militaru@unibuc.ro.
- [CV](https://gigelmilitaru.wordpress.com/wp-content/uploads/2015/09/cv_ro.pdf), corroborated by [1997 faculty bibliography](https://biblioteca-digitala.ro/reviste/carte/universitatea-bucuresti/lista-lucrarilor-stiintifice-cadrelor-didactice-facultatea-matematica_1997.pdf#page=133), records doctorate in 1994 (noncommutative algebra and graded rings) under Constantin Năstăsescu; professor since 2002 in the CV. [Personal publication list](https://sites.google.com/view/gigelmilitaru/publications) has entries [1] through [67] on published papers (including the International Journal of Mathematics item with 2027 bibliographic year), beginning in 1991, plus preprints. Includes Journal of Algebra, Israel Journal of Mathematics, Journal of the London Mathematical Society, Annales de l'Institut Fourier and other established venues. [2020 CRC monograph with Ana Agore](https://www.routledge.com/Extending-Structures-Fundamentals-and-Applications/Agore-Militaru/p/book/9780815347842). [2025 refereed Kimura-semigroup/YB work](https://researchportal.vub.be/en/publications/the-set-theoretic-yangbaxter-equation-kimura-semigroups-and-funct/).
- Native ScienceMadeReadable find_people("Gigel Militaru") returned no records; surname query and department/topic match located [A5056470367](https://openalex.org/A5056470367) (G. Militaru, raw counts 118 publications, 1,363 citations, h-index 19, 1993–2025). get_profile confirms correct authorship of older algebra works, but **two 2025 6G engineering papers of Gheorghe Militaru are merged into this profile**, so do not equate raw counts with clean individual metrics. The tool separately identifies engineering namesake A5008943939. Google Scholar profile was inaccessible in web tool. 
- [Hexagon submitter profile](https://hexagonmath.org/users/user_712802fe-cfde-4326-a356-c4a3954f99cf) lists ORCID 0000-0003-4243-6630, but [2025 engineering conference paper](https://icmie.ro/index.php/icmie/article/download/214/143#page=1) explicitly assigns that identifier to Gheorghe Militaru at Politehnica Bucharest, with a different institutional email and subject. ORCID frontend needed JavaScript and public API was inaccessible. Treat this as an apparent identity-metadata conflict, not evidence of deception or a confirmed ORCID for the algebraist. University affiliation and email match the author line at the end of arXiv:2612.01235.

## 2. Native Hexagon profile and exact versions

Four works on the profile, not four additional works beyond arXiv counterparts:

- [2611.00445v1](https://hexagonmath.org/2611.00445v1), Solutions of the set-theoretic quantum Yang–Baxter equation arising from posets, Nov 15; mixed human/AI text, all parts declared understood by human.
- [2611.00531v3](https://hexagonmath.org/2611.00531v3), Which groups are automorphism groups of racks?, version history Nov 16, Nov 21, Dec 9. Mixed human/AI text, all parts understood. The overview abstract and version date are stale relative to version-history/PDF details (dicyclic condition differs); prefer PDF proposition 3.5 and dates in version history.
- [2612.00662v3](https://hexagonmath.org/2612.00662v3), When does a solution of the set-theoretic braid equation arise from a skew left brace?, first Dec 7, v3 Dec 16; primarily human-written text, all parts understood. Latest direct Hexagon PDF was inaccessible; matching arXiv v2 (Dec 16) was available.
- [2612.00088v1](https://hexagonmath.org/2612.00088v1), The solution of Douglas' factorization problem, Dec 1. Marked work in progress, primarily AI-generated, human understanding no parts. [PDF](https://hexagonmath.org/pdf/2612.00088v1) explicitly credits Claude and claims an algorithm for cyclic-factor matched pairs, classifications through nm≤2000 and a formula for MP(4,m). These are unverified claims, not a solved-problem attribution here.

## 3. Recent primary texts and mathematical program

The author's personal site identifies six single-author AI-assisted arXiv preprints and one recent coauthored preprint. Read PDF abstracts and selected theorem/acknowledgment passages, and screened the six single-author PDFs plus the coauthored and Douglas PDFs by exact text finds for Pokulev, orbit series, reductiv/reductivity where applicable. No matching personal attribution or use found. Search queries also included "Gigel Militaru" "Pokulevskii", "Militaru" "quandle-orbit-series", Hexagon/title combinations, bibliography/ORCID/affiliation searches.

| Primary source | Mathematical contribution |
| --- | --- |
| [arXiv:2610.30845v2](https://arxiv.org/pdf/2610.30845v2) | Bipartite unitary YB solutions from multisets of permutations; classification, automorphism groups and finite enumeration. |
| [arXiv:2610.39228v3](https://arxiv.org/pdf/2610.39228v3) | Every abstract group is an automorphism group of a set-theoretic YB solution, including finite realizations for finite groups; transfer of graph automorphism groups via three constructions. |
| [arXiv:2611.03380v1](https://arxiv.org/pdf/2611.03380v1) | Constructs idempotent braid solutions realizing centralizers of families of maps, derives counting formulas. |
| [arXiv:2611.15540v2](https://arxiv.org/pdf/2611.15540v2) | Four poset-based families, including sorting comparable pairs (idempotent) and constructions with explicit automorphism groups. |
| [arXiv:2612.01235](https://arxiv.org/pdf/2612.01235) | Rack/quandle automorphism group representation obstruction for Q8 and generalized quaternion/Hamiltonian groups; positive families including all finite abelian, dihedral, alternating and SL(2,3). Prop. 3.5 states Dic_n with n odd, n≥2. |
| [arXiv:2612.11635v2](https://arxiv.org/pdf/2612.11635v2) | Three recognition criteria for exact realization by skew left braces; irretractable nondegenerate solutions recognized via a subgroup of Sym(X)×Sym(X), and 8m-point counterexamples to four necessary conditions. Open Question 3 asks for full embedding of skew left braces into bijective or involutive solution category. |
| [arXiv:2610.15347](https://arxiv.org/pdf/2610.15347) | Agore–Chirvasitu–Militaru categorical program; Płonka bi-magmas and Baaj–Long–Skandalis solutions, Lyubashenko-type and brace-image questions. Reuses material from a 2023 preprint. |

Read the 2025 [arXiv:2303.06700v3](https://arxiv.org/pdf/2303.06700v3) abstract and introduction: equivalence of FS solutions and pointed Kimura semigroups, classification and automorphism groups via functional graphs. This establishes mathematical continuity before the recent solo AI-assisted work.

In rack paper p.16, author credits Claude Opus 5.5 and Fable 5.2 for literature search, verification, constructions/proofs and drafting, declares author-level checking. Brace paper p.30 acknowledges Claude Opus 5.5 and ChatGPT 6.2 Astra, including Claude-generated C/Python enumeration programs available on request; author declares independent checks. These are transparent author attestations, not independent validation of every theorem. 

## 4. Related work, not a citation of ours

Rack-paper Q2 and Q4 list A. Saki (arXiv:2611.35041, Zenodo 24964001) with negative answer to all-centerless-group representability (smallest order 72) and finite rack/quandle automorphism-group equivalence; Q3 lists H. C. Jung DOI 24749567 and 24894482. These are Militaru's reported updates; attempted direct Saki PDF open failed. The brace paper p.30 thanks Saki again for a response to Q1, counting braid solutions arising from skew left braces of prime-cube order, [DOI 25188510](https://doi.org/10.5281/zenodo.25188510). No demonstrated chain from our results. 

## 5. Concrete mathematical bridge (our analysis, not external attribution)

Militaru's rack paper Proposition 3.8 concerns a generating union C of conjugacy classes in a centerless group G: restriction identifies Aut(C) with the setwise stabilizer of C in Aut(G), and Inn(C) with G. Independently, iterated pointwise orbit-series terms in this setting have the normal-closure description: H_0=G, C_0=C, H_(i+1)=<c^(H_i)> and C_(i+1)=c^(H_i). Thus our G-35 normal-closure tower stabilization bounds and Q-01 extension framework are natural tools for quantitatively analyzing these realizations. For a nonidentity class in a nonabelian simple group, every such class generates G, so the orbit is already connected (a single class stabilizes at depth 0; a union with more than one class at depth 1 for a nonidentity point).

More explicitly, Proposition 3.4 constructs X_n=Z/nZ disjoint union P={p_+,p_-}, n≥3, where j▷k=2k-j, p_e▷k=p_-e, j▷p_e=j+e, p_e▷p_delta=p_e. Aut(X_n)=Inn(X_n)=D_n. For principal orbit series Q_0=X_n, Q_(i+1)=Orb_Inn(Q_i)(x), define d(x) as minimum i with Q_i=Q_(i+1).
- The two first inner orbits are Z/nZ and P: translations j→j+1 act transitively on the first, reflections swap the second.
- X_n restricted to Z/nZ is the dihedral quandle R_n; for even n the next orbit on a parity class is isomorphic to R_(n/2) via j=r+2u. For odd n, R_n is connected.
- Set n=2^s m (m odd). For x in Z/nZ the successive sizes are n+2, n, n/2, …, m; hence d(x)=s+1. For x in P, the sizes are n+2, 2, 1, hence d(x)=2. All principal orbit series trivialize precisely when m=1, i.e. n is a power of two; maximal stabilization depth max(2,1+v_2(n)).
- Independently implemented the displayed operation in JavaScript and iterated closures under all right translations on the current subset for all n=3,...,64 (62 sizes), representative x=0 and p_+. All verified against the formula; transitivity of the two first orbits transfers these evaluations to every point. This is a short direct calculation, not a claim of priority or Lean verification. No source asserts Militaru knew or used this calculation. 

Potential research direction: investigate representability as Aut(Q) under prescribed OS/tOS depth bounds; and analyze the brace paper's recognition conditions and categorical Question 3 in relation to our Q-21 residual finiteness of free skew braces/strong biquandles, with no claimed implication. 

## 6. Registry delta and limitations

No additions/reclassifications. 15 research-use groups (14 author/project identifiers); 82 total records. This was a focused author/profile and mathematics comparison, not an exhaustive search of all 67 listed journal papers, nor an independent audit of all recent proofs. Exact-text finds can miss variants and metadata may lag. No author was contacted.
