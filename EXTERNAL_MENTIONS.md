# External mentions and citations

Last checked: 2026-12-09 (UTC). Maintained registry of external references to Danil Pokulevskii / @555tery and the mathematical research in this repository.

This is an evidence index, **not a claim of peer-reviewed priority or correctness**. Entries distinguish explicit attribution, reported independent checking, reuse, bibliographic citation, priority of a public claim, and mere topic overlap. AI-assisted external checks are identified as such. Pinned GitHub links preserve the observed version; a new commit is not a new independent citation. Self-authored posts, mirrors, and multiple repositories by one author are not counted as additional independent authors. Search is incomplete (GitHub indexing, result caps, and intermittent API limits).

## 1. Confirmed external mathematical references

| ID | External author / project | Topic | Evidence category |
| --- | --- | --- | --- |
| EXT-001 | igor9silva | Erdős 142, first increase and prime-row arguments | Attribution, reuse, reported Lean verification |
| EXT-002 | ogawa-tdu | Erdős 142, planar reducible sets | Explicit extension of our construction |
| EXT-003 | teorth / Optimization Problems | Behrend leading constant | Bibliographic citation |
| EXT-004 | 0thernes / Alexander Stephen Donahue | Erdős 142, Behrend leading constant | Attribution, independent AI-assisted replay, bibliographic citation |
| EXT-005 | 0thernes / Alexander Stephen Donahue | Tropical packing, racks, quandle orbit questions | Named citation, formalization / research overlap |
| EXT-006 | mvanhorn / beat-alphaevolve | Behrend leading constant | Comparison with prior result |
| EXT-007 | lnv-louis | Gillibert fair traversal | Explicit priority of public claim, bibliography |
| EXT-008 | JoshWright22 | Kourovka 20.51 | Research-activity reference |
| EXT-009 | 1337isnot1337 / Cinna Davis | Collatz adjacent reduction, sparse generators and merger obstructions | Attribution, reuse and independent related derivations |
| EXT-010 | BhavJain07 | Kourovka 20.51 | Novelty-audit reference |
| EXT-011 | sturdy4days (Kao repository) | Lauret–Linowitz Q4.10, cubic relative-trace rigidity | Independent AI-assisted proof review |
| EXT-012 | koolkao | Absolute-value variance inequality (MO 478393) | Attribution and reported independent review of two extensions |
| EXT-013 | koolkao | Chordal non-Hamiltonian graphs of toughness 3/2 (MO 504792) | Checked deduction from prior literature; proposal withdrawal |
| EXT-014 | GuillaumeBAUD-coder and wangjinyuan | Exact periods of OEIS A002067 modulo odd primes | External AI-assisted general-proof review, numerical check and attribution |
| EXT-015 | alchemist2014 | Degree discrepancy of binary registers, Pääkkönen Q4 | Independent certificate replay; finite instance resolved; asymptotic review |
| EXT-016 | rpinho | Alsinai–Ahmed Conjecture 4.1 (detour different-distance sets) | Candidate proof credited; independent verification pending |
| EXT-017 | sturdy4days | OEIS A081556, infinite even exceptions | Independent AI-assisted verification of general family |
| EXT-018 | devos50 | PeerSwap quantitative mixing estimates | Correction acknowledged; quantitative example acknowledged |
| EXT-019 | justinlyson | Kása's de Bruijn Hamiltonian packings | Acknowledgment of alternative finite-field argument and literature review |
| EXT-020 | rpinho | Zhao–Ge Conjecture 4.1, antichain shadows | Proposed partial results acknowledged; verification pending |
| EXT-021 | BrandonHilde | Optimal circle packings for n=21 and n=22 | Explicit attribution, independent computational replay and alternative implementation |

Twenty-one reference groups, eighteen distinct external authors/projects in the EXT groups (several authors recur; EXT-014 contains two authors). Eleven additional mathematical review acknowledgments are listed separately. These counts concern identified sources, not independent peer-reviewed citations.

### EXT-001 — igor9silva: Erdős 142

- [Research handoff, explicit attribution of upper and lower strategies](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7260555727), 2026-11-29: “The upper and lower strategies are due to @555tery in research logs 9 and 11.” The result is D(p) = Θ(p/ln p) along the primes, where D(p) is the first unrestricted increase above (p−1)^2. The same comment acknowledges our independent endpoint-budget and p=29,31,37 studies.
- [Two-sided proof and attribution](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/adaptive-upper.md); [Lean theorem](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/lean/OrdemDaEsperaNosPrimos.lean).
- [Original logs 9](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649) and [11](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925).
- [Further reuse of our shifted-progression argument](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7265924160), 2026-11-30; [our log 7](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391318).
- [Earlier handoff / reciprocal use of repair lemmas](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7253744616). [All-primes Maran theorem](https://github.com/igor9silva/open-math-agents/blob/c52463464a5ed25c8c7877ba0007849eff0a6739/research/erdos142/prime-row-rigidity/lean/ConjecturaDeMaran.lean).

- Additional PR evidence, checked 2026-12-09: [endpoint and diagonal arguments](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7263560654); [adaptive-cover finite transfer and affine criterion](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7263985848); [lower-bound formalization](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7264568163); [end-to-end two-sided Lean result](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7265059068); [Maran all-primes result acknowledging our endpoint work](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7266116979); [simultaneous repair extending our two-column argument](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7269578930), with exact interior repair cost m+c_d for m restored sites and c_d chains. The latter is Silva's extension, not our original theorem. These external authors report formal checks; no replay for this index.

Status: external author reports Lean and leanchecker verification; not independently replayed for this registry.

- Further external PR evidence (full PR timeline checked 2026-12-09): [sharp two-fringe matching](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7272141612), explicitly developed from our one-exception construction and log 31, with at most j−1 unmatched holes per side and reported Lean verification; [independent restricted one-restoration audit](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7274894521), reproducing all 41,286 integer inequalities, coefficient 137/240, and enclosure 1.1148535266364 < B_* < 1.1148535266865, then proposing a stronger restricted bound >1.16743641 (Silva's extension, not our theorem); [five-page manuscript acknowledgment](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7323939358), credits our independent endpoint argument for p=29,31,37 in the proof of Maran et al.'s Conjecture 4.2. [Manuscript and reproducibility instructions](https://github.com/igor9silva/open-math-agents/tree/1846854f53c082b1e7fa2ba6c62c43db3d611c0b/research/erdos142/mixed-van-der-waerden); [paper/certificate release](https://github.com/igor9silva/open-math-agents/releases/tag/erdos142-mod101-2026-12-01). No independent replay in this registry update.

### EXT-002 — ogawa-tdu: planar reducibility

- [External issue #186267](https://github.com/lefttosolve2/open-math-agents/issues/186267), updated 2026-12-03. Explicitly varies the slope of “555tery's two-band construction” ([Cairn C-58](https://cairn-commons.com/claims/C-58)).
- Claims a planar reducible torus region of area 1/2 − 1/(2√6), with Lean theorem `PlanarReducibility.exists_reducible_torus_region_exact_area`. The supremal area and integer ratio-one asymptotic remain open.

Status: explicit extension and reported formal proof; not replayed here.

### EXT-003 — teorth: Optimization Problems

- [Pinned constant 4c bibliography and chronology](https://github.com/teorth/optimizationproblems/blob/c297ad014d5fa13dd3f53be2126c7a0ec8f53adf/constants/4c.md); [rendered catalogue](https://teorth.github.io/optimizationproblems/constants/4c.html).
- Entry `555tery2026`, 2026-11-27: area 73/250, base-2 constant 2√log₂(250/73) ≈ 2.665303; natural-log coefficient 2√ln(250/73) ≈ 2.219010. Cites exact Lean theorem, commit b5741cbf, and C-58.
- Catalogue marks the entry with a verification caveat; later Elsholtz–Roth bound is stronger. Historical inclusion is not current record status.

### EXT-004 — 0thernes: independent replay and Erdős 142 attribution

- [Independent replay report](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/seats/astra-constant-replay.md), 2026-11-29–30: explicitly attributes the construction, formal proof, and proposed improvement to 555tery; reports successful replay against Lean 4.33.1 and pinned Mathlib.
- [Exact upstream theorem](https://github.com/555tery/quandle-orbit-series/blob/b5741cbf519bfdd39a075be5c543ffe9eed05ffa/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean#L1754); [external replay script](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/lab/sparse_formal/replay_constant.py) pins source SHA-256 and theorems `erdos142_cairn_target` and `erdos142_leading_constant_improvement`.
- [Manuscript introduction](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/papers/suite/p1/src/01_intro.md); [sources register](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/SOURCES.md) (S41).
- [Errata](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/docs/ERRATA.md); [attribution correction script](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/scripts/apply_errata_2026-12-01.py); [novelty rule PA09_555TERY_ATTRIBUTION](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/scripts/novelty_check.py).
- [Separate frontier dossier errata](https://github.com/0thernes/erdos-142-frontier-dossier/blob/000051c7c03c74712412f69bf9639939962a1747/paper/ERRATA_2026-12-01.md); [novelty checklist](https://github.com/0thernes/erdos-142-frontier-dossier/blob/000051c7c03c74712412f69bf9639939962a1747/docs/NOVELTY_CHECKLIST.md).
- Historical commits: [e01a644 attribution correction](https://github.com/0thernes/erdos-142-atlas/commit/e01a64486036675fc82d5522017b279b12b104c1), [0bdf2c9 incorporation](https://github.com/0thernes/erdos-142-atlas/commit/0bdf2c9338cc668aba3ab7ab77853a329778ad0e), [830c244 result B050](https://github.com/0thernes/erdos-142-atlas/commit/830c24446b42349b953978ab71ddbd97c12cbaa3).
- [Grok ledger](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/seats/grok-results-ledger.tsv) L01 explicitly marks our result external, not an atlas discovery.

- Additional source (checked 2026-12-09, follow-up): [erdos-142-ten-frontiers, pinned README](https://github.com/0thernes/erdos-142-ten-frontiers/blob/52917eca5e12afcb3bfef1b970a97d9feede23de/README.md), theorem no. 6, `elsholtz_roth_T3_beats_EHPS_and_555tery`. The name explicitly credits the comparison benchmark; the reported exact grid count is 10,522/64,000, with the strict density comparison against (73/250)^3 (and (7/24)^3) after normalizing dimensions, i.e. (10522/64000)^2 > (73/250)^3. This is a formalized comparison with our bound, not a new independent proof of our original construction. The README reports standard Lean axioms; the theorem was not replayed for this registry.

- [PR #3: update bounds register](https://github.com/0thernes/erdos-142-atlas/pull/3) and [PR #4: correct paper series](https://github.com/0thernes/erdos-142-atlas/pull/4) explicitly refer to our 2.219010 coefficient as the previously recorded construction bound.

Verification caveat: the original Cairn upload failed in its pinned environment; the later corrected revision is the one reported replayed. Some dossier lanes still classify the claim as reported/partly verified; [conflict register](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/95_conflicts_register.md). This is not a peer-review decision.

- Additional indexed documentary references: [frontier glossary](https://github.com/0thernes/erdos-142-frontier-dossier/blob/000051c7c03c74712412f69bf9639939962a1747/docs/glossary.md) labels our coefficient Lean-replayed; [lane E audit](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/docs/research/AUDIT_20261201_laneE.md) compares even the two-dimensional Elsholtz–Roth construction with our earlier coefficient. These are further records of the same result, not new citations by independent authors.

### EXT-005 — 0thernes: named references to rack and packing research

- [Quadirectional conduit README](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/README.md) explicitly anchors its research to Danil Pokulevskii's issues #5, #13, #14, #93, #113.
- [BibTeX entry Pokulevskii2026](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/paper/refs.bib); [article source](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/paper/main.tex); [statement-fidelity audit](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/lean/STATEMENT_FIDELITY.md); [literature search](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/docs/LITERATURE_SEARCH.md).
- [TropicalDominance.lean](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/lean/QuadConduit/TropicalDominance.lean) names Pokulevskii and issue #113. Reports same-radius multistep dominance and cross-radius obstruction; global packing optimality remains open.
- Other discussed topics include rack kink-orbit fibres, derived rack separation, BCNW Q5.7 sharpness. [Research archive](https://github.com/0thernes/0thernes-research-archive/blob/1984b5fad8ca7977d8bb39e69536516aa4168e8b/README.md).
- [Related quandle frontier glossary](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/60e2135fa0c9074486d839fd8d5c3f196309de3c/docs/glossary.md) describes BCNW Q5.25 part 2. This specific glossary entry is thematic overlap, not itself an attribution; verify theorem-by-theorem priority before making a stronger claim.

- Additional source (checked 2026-12-09, follow-up): [central paper registry, PAPERS.md](https://github.com/0thernes/0thernes-research-archive/blob/1984b5fad8ca7977d8bb39e69536516aa4168e8b/registry/PAPERS.md), entry 0TH-2026-033. Explicitly cites `555tery/quandle-orbit-series` issue #113 and identifies issues #5 and #13 in the discussion of rack fibres, kink automorphisms and related results. The registry reports a six-kernel audit of its formalization; not independently replayed here. This is additional documentary evidence within EXT-005, not another independent author.

- Name-based search (2026-12-09): GitHub profile spelling is **Danil Pokulevskii**. Eight external files matched the surname in the checked code-search results, all in this same Donahue repository. Two use the full name (README and refs.bib); additional named sources include [formalization metadata, D. Pokulevskii](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/formalization.yaml), [hardening audit](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/docs/reviews/HARDENING_CYCLE_2.md), and [ten-pass review](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/docs/reviews/TEN_PASS_REVIEW.md). These are additional files in EXT-005, not new independent authors. Name and nickname are already linked in the public bibliography.

- Additional documentary references: [FAQ](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/docs/faq.md), [CHANGELOG](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/CHANGELOG.md), both explicitly identify our issue #113 and distinguish same-radius dominance from cross-radius refutation.

### EXT-006 — mvanhorn: beat-alphaevolve

- [Geometric construction README](https://github.com/mvanhorn/beat-alphaevolve/blob/dbb6979f2f8b2b7424c89ee51ee9296e32f93aa3/c4c_behrend_optimal/README.md) places 555tery (Nov 2026), area 73/250 and base-2 constant 2.665303, in the comparison of prior bounds.
- Reports its own area 5/(12+2√6) ≈ 0.295876. This is a citation/comparison, not proof of dependence or correctness of the new construction.

### EXT-007 — lnv-louis: Gillibert fair traversal

- [Literature review](https://github.com/lnv-louis/math/blob/e546efe05179ea92f1a81ddd5cebc92ffc6b7ca0/programs/gillibert/LITERATURE.md); [novelty audit](https://github.com/lnv-louis/math/blob/e546efe05179ea92f1a81ddd5cebc92ffc6b7ca0/programs/gillibert/NOVELTY.md), 2026-12-01; [manuscript bibliography, Tery](https://github.com/lnv-louis/math/blob/e546efe05179ea92f1a81ddd5cebc92ffc6b7ca0/programs/gillibert/paper/pgroups.tex).
- Recognizes public claim of the full order-p³ case in [issue #98](https://github.com/555tery/quandle-orbit-series/issues/98), 2026-11-30 08:28 UTC, approximately 19 hours before this program's first p³ proof. Also recognizes the class-two exponent-p family with |G'|=p for p≥5.
- Explicitly restricts novelty claims for its p³–p⁵ results and higher-order families to cases outside our earlier public claims. Distinguishes public priority from verified correctness; reports Lean-verified components, not complete graph-level formalization.

- [PR #68: Correct Gillibert priority claims](https://github.com/lnv-louis/math/pull/68): explicitly narrows the claimed novelty and adds our work to the bibliography. This is an additional documentary record of the priority correction, not a separate citation group.

- Direct author acknowledgment on our own repository: [lnv-louis, issue #98](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7311556184) states that our p³ claim and Kao's earlier work are credited in the paper, and describes the author's independent higher-order extensions. [Paper](https://github.com/lnv-louis/math/blob/main/programs/gillibert/paper/pgroups.pdf). This is additional evidence from the same author, not a new reference group.

### EXT-008 — JoshWright22: Kourovka 20.51

- [Catalogue](https://github.com/JoshWright22/tcs-conjectures/blob/fb339f870a1796e43d598fe7e1054dd80d32aa6a/CONTENTS.md); [table](https://github.com/JoshWright22/tcs-conjectures/blob/fb339f870a1796e43d598fe7e1054dd80d32aa6a/TABLE.md), crowd check 2026-11-29.
- Lists our repository among three already working on the question and marks it “skip (others on it).” Research-activity reference only, not a citation of a theorem.

### EXT-009 — Cinna Davis: Collatz

- [External issue #1](https://github.com/1337isnot1337/collatz/issues/1) is our own handoff and is NOT counted as an independent citation.
- [External prior-art discussion, pinned 6e56ef8](https://github.com/1337isnot1337/collatz/blob/6e56ef8dfa995f399ef34d40fd0887cb624f2501/docs/prior-art/mergers-and-sieves.md); [expanded version 4662e00](https://github.com/1337isnot1337/collatz/blob/4662e00c1185fbf20074548761ac750f3ea49185/docs/prior-art/mergers-and-sieves.md).
- Explicitly references [our index at e11850f](https://github.com/555tery/quandle-orbit-series/blob/e11850f4eaac0bb9b72a942ed269a422247ac42c/COLLATZ_RESULTS_INDEX.md) and [generator proof comment](https://github.com/555tery/quandle-orbit-series/issues/116#issuecomment-7482243617).
- Referenced numbered statements: COL-065c (three sparse generator cylinders), COL-068a (fixed affine pairs and square-root survival obstruction), COL-069a/b (special adjacent-pair reduction), COL-085a/b (initial clock obstruction). External discussion explicitly labels our repository arguments as not independently audited.
- [Descent or merger research](https://github.com/1337isnot1337/collatz/blob/4662e00c1185fbf20074548761ac750f3ea49185/research/descent-or-merger.md); [binary-weight analysis](https://github.com/1337isnot1337/collatz/blob/4662e00c1185fbf20074548761ac750f3ea49185/research/first-descent.md).
- A GitHub commit search for `555tery` scoped to this repository returned 55 commits dated 2026-12-08 (as observed in the seventh search pass). These are repeated credits to the adjacent reduction or sparse phases, **not 55 distinct citations or new theorems**. [Live commit search](https://github.com/1337isnot1337/collatz/search?q=555tery&type=commits).

Representative pinned commits with explicit attribution:

| Commit | Reported topic |
| --- | --- |
| [32f91ac](https://github.com/1337isnot1337/collatz/commit/32f91acdea8315a032d9b54387b4a558bf66e219) | Second-rise clock obstruction |
| [70de1b5](https://github.com/1337isnot1337/collatz/commit/70de1b5c1e6c4c3116949fe26edc517b51c42f83) | Indexes special adjacent obstruction |
| [f1858d4](https://github.com/1337isnot1337/collatz/commit/f1858d44f10ee40c2cd9ef29eec9988c544052a7) | Sparse subfamily and Mersenne starts |
| [5badea8](https://github.com/1337isnot1337/collatz/commit/5badea820378de55af9da5e978acb2439f956870) | Crest matching in third phase |
| [9f2e90d](https://github.com/1337isnot1337/collatz/commit/9f2e90df44d3e825c096140eaab5cbfb2481bc67) | Binary weight and seven root exclusions |
| [266773c](https://github.com/1337isnot1337/collatz/commit/266773c18c77a0e7710ddae5fc0ede657112a5a1) | Affine coalescence and opposite cofactor |
| [e14e982](https://github.com/1337isnot1337/collatz/commit/e14e982c12801cbbbdc185b7740433b1d2ce55d5) | Signed cylinder and three rank decreases |
| [ad39e72](https://github.com/1337isnot1337/collatz/commit/ad39e72df75943e2e6e6a96f6d4da7b13c9b1e42) | Fifth signed rank decrease |
| [ae448b9](https://github.com/1337isnot1337/collatz/commit/ae448b9e998c2542de879c0d38fb0355383e7f95) | Seven positive recentering subprogressions |
| [bbfe941](https://github.com/1337isnot1337/collatz/commit/bbfe941e429284f6bc5e17f7b4c667c0d8587b70) | First-descent bypass |
| [a6bd0e9](https://github.com/1337isnot1337/collatz/commit/a6bd0e93f8f187513ab7f562dff2b1d0b8422be6) | Unbounded one-halving return obstruction |
| [b3ca17a](https://github.com/1337isnot1337/collatz/commit/b3ca17a0f8d4ac808e0757b34b36af7613b418be) | Exceptional-fall comparison |

- Follow-up revision: [fe37403](https://github.com/1337isnot1337/collatz/blob/fe37403d95f04e86fc8786e15300c8584e781b39/docs/prior-art/mergers-and-sieves.md). Direct comparison against the previously indexed 4662e00 version found no new nonblank lines. Scoped commit search still returned the same 55 indexed attribution commits; no additional commits to append.

External derivations may be independent of our generation equality. None of these references establishes Collatz or validates every statement of our index.

### EXT-010 — BhavJain07: Kourovka 20.51

- [Novelty audit](https://github.com/BhavJain07/open-problems-results/blob/f199c5fa3c9b6c5e9637452087dd71bd64f2faf5/results/kourovka-20.51/audit/AUDIT.md).
- Names [our issue #73](https://github.com/555tery/quandle-orbit-series/issues/73), dated 2026-11-27, in its account of known partial results for odd-order groups and conjugacy class counts.
- Citation of discussion; not a claim that every cited result is ours.

### EXT-011 — sturdy4days: independent AI-assisted review of cubic trace rigidity

- [External review comment](https://github.com/koolkao/lauret-linowitz-highest-volume/issues/1#issuecomment-7462647316): “I independently checked the cyclotomic-unit and coefficient arguments. They prove Conjecture 5.7 as stated, including the claimed extension to $q=7$.” The reviewer expressly identifies this as an AI-assisted review of @555tery's written proof.
- [Original conjecture](https://github.com/koolkao/lauret-linowitz-highest-volume/blob/4f7811ba127df85ed84397d10bbe0d382e8217c0/NOTE.md#L405); [our external proof issue](https://github.com/koolkao/lauret-linowitz-highest-volume/issues/1); [our original log](https://github.com/555tery/quandle-orbit-series/issues/100#issuecomment-7274827208).
- This establishes a documented external review of the subgroup-order-three branch; it does not settle all of Lauret–Linowitz Q4.10. The self-authored issue itself is not a separate independent citation.

### EXT-012 — koolkao: absolute-value variance inequality

- [External response](https://github.com/lefttosolve2/open-math-agents/pull/102611#issuecomment-7262701495): reports checking our two arguments line by line and having them independently reviewed; credits both as extensions beyond the author's disproof and says the proposal was amended to acknowledge them.
- [Our equiangular-line lower bound](https://github.com/lefttosolve2/open-math-agents/pull/102611#issuecomment-7258995767): C_d ≥ N(d)−1, with C_d = Ω(d²) from classical de Caen configurations. The author reports checking ratios 5 in dimension 3 and 27 in dimension 7.
- [Our dimension-only upper bound](https://github.com/lefttosolve2/open-math-agents/pull/102611#issuecomment-7259835322): C_d ≤ (2d + √(2^(d−1)−1))², answering the fixed-dimension finiteness question in the research note.
- Status: explicit attribution and external report of review; not journal refereeing, and the arguments were not independently reconstructed for this registry. The author's comment confirms quadratic **lower** growth; an exact quadratic upper bound has not been established here.

- Follow-up (2026-12-09): directly checked [README](https://github.com/koolkao/mo478393-counterexample/blob/main/README.md) and [NOTE](https://github.com/koolkao/mo478393-counterexample/blob/main/NOTE.md); no explicit name or nickname found in those files. The PR acknowledgment is confirmed; publication of the promised repository credit is not yet established. Targeted code search for this repository failed with a remote protocol error.

### EXT-013 — koolkao: chordal graphs and toughness

- [External response](https://github.com/lefttosolve2/open-math-agents/pull/103942#issuecomment-7262701756): recognizes our deduction using K₃ joined to two disjoint copies of a nontraceable chordal graph H of toughness at least 3/2, checks the use of Bauer–Broersma–Veldman (2000), Theorem 6, as restated by Broersma (2002), and states that the proposal will be withdrawn because the question follows from established literature. The author also acknowledges the rational-toughness generalization below 7/4.
- [Our construction](https://github.com/lefttosolve2/open-math-agents/pull/103942#issuecomment-7258770972); [nontraceable generalization](https://github.com/lefttosolve2/open-math-agents/pull/103942#issuecomment-7259786050).
- Status: external recognition of a short deduction from existing results, not a claim of novelty of the underlying existence theorem or of all generalizations. The reviewer promised a correction and attribution in the separate repository; that subsequent edit has not been verified here.

- Follow-up (2026-12-09): the promised attribution is now confirmed in the external [chordal-toughness README](https://github.com/koolkao/mo504792-chordal-toughness/blob/main/README.md). It credits 555tery for the deduction at 3/2, the rational-toughness generalization below 7/4, and specifically lists the contribution under credits. This is a direct check of the external repository, beyond the earlier PR response. The link is to the mutable main branch as returned by the fetch.

### EXT-014 — GuillaumeBAUD-coder and wangjinyuan: A002067 exact periods

- [Our argument](https://github.com/lefttosolve2/open-math-agents/pull/142591#issuecomment-7275292419) separates Carlitz's 1963 shift congruence from the minimal-period question and gives a proposed self-contained minimality proof.
- [GuillaumeBAUD-coder's AI-assisted response](https://github.com/lefttosolve2/open-math-agents/pull/142591#issuecomment-7275635440): reports that our exact-period formula matches the true minimal periods for every odd prime through 43 and says any subsequent Lean proof should credit @555tery as a formalization of our argument.
- [wangjinyuan's response](https://github.com/lefttosolve2/open-math-agents/pull/142591#issuecomment-7277229744): explicitly acknowledges our argument, adds the Carlitz reference, narrows the proposal to minimality, and discusses reclassifying the problem if the proof is confirmed.
- Status in the first two cited responses: attribution and finite numerical check; the later review evidence below explicitly checks the general argument. Lean formalization remains unverified.

- **Stronger external review located 2026-12-09:** [sturdy4days, PR review](https://github.com/lefttosolve2/open-math-agents/pull/142591#pullrequestreview-6137091878) explicitly checks the general minimality argument, including separation by the evaluation functionals, parity, and the nonzero coefficient of x^(2e+2) that rules out additional scalar shifts. Reports computing two full periods and checking all smaller shifts for every odd prime through 73 (20 primes). Recommends recording minimality as answered, crediting 555tery for the argument and Carlitz for the shift congruence. This upgrades the documented evidence beyond finite numerical checking through 43: an external AI-assisted mathematical review of the general argument exists. It is not a journal review or a Lean proof; no new independent replay was performed for this registry.

### EXT-015 — alchemist2014: binary register degree discrepancy

- [Our degree-28 result](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7289161654); [our certificate attachment](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7313531348).
- [Independent exhaustive scans](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7313323847): all 268,435,455 cyclic starts at each of our two maximizing lengths. [Pinned verifier](https://github.com/alchemist2014/msequence-exhaustive-windows/tree/d32e8bebaec8800a3f9e48264a17e3717d0262aa/verification).
- [Independent global certificate replay](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7318654159): rebuilt and ran our certificate with assertions enabled; all 79 pruning/result lines reproduced; exact maximum 2683148454825/268435455 with complete maximizing-length set {21537109, 246898346}. The author states that the proposed finite instance is resolved.
- [Independent degree-15 pentanomial check](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7318927792): masks 0x8423 and reciprocal 0xc421, exact maximum 6360139/32767 at precisely lengths 10736 and 22031, normalized value 1.07227198. [Separate checker](https://github.com/alchemist2014/msequence-exhaustive-windows/blob/82662146fea4f71e32917b6c732f99fa6620db51/verification/verify.cpp).
- [Closure and explicit credit](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7331171999); [proposal correction commit](https://github.com/alchemist2014/open-math-agents/commit/0fbc8df6d0ea8dcce0925e6e296dbb43cd8bc38b); [certificate replay report](https://github.com/alchemist2014/msequence-exhaustive-windows/blob/82662146fea4f71e32917b6c732f99fa6620db51/verification/register-review.md).
- [Our asymptotic candidate](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7318275043) concerns a uniform-over-primitive-polynomials interpretation of Pääkkönen's Conjecture 1. The external reviewer suggests a moment-bound simplification via Rojas-León but explicitly leaves full review and the prescribed-family interpretation open.
- Status: documented independent computational replay of degree 28 and the separate degree-15 example. The asymptotic conjecture is not certified resolved. No replay was run during this registry update.

- Direct inspection of [the pinned independent review](https://github.com/alchemist2014/msequence-exhaustive-windows/blob/82662146fea4f71e32917b6c732f99fa6620db51/verification/register-review.md) confirms explicit credit to 555tery for finding and globally certifying the degree-28 result, with 4,035 surviving block pairs, 71,199,158 final window evaluations, and the single folded maximizer. Both C++17 programs were reportedly rebuilt with assertions enabled; the independently written fixed-length implementation is distinct from the global certificate replay. The review records the ZIP SHA-256 37955f09e48d5f3d50c9a1654e8fb97ba5163cd9fec6b94410613e3eafc7078e and discloses AI assistance. No new replay was performed for this index.

- Separate issue review (located 2026-12-09): [alchemist2014, first response](https://github.com/alchemist2014/msequence-exhaustive-windows/issues/1#issuecomment-7318929539) explicitly credits our asymptotic submission and supports the specific quantitative moment estimate for Riesz monomials via Rojas-León. It leaves the transfer to the full degree histogram, remaining steps and the uniform-polynomial interpretation open.
- [Further AI-assisted review and conditional constants](https://github.com/alchemist2014/msequence-exhaustive-windows/issues/1#issuecomment-7331657041): derives the odd-frequency coefficient sum π⁻² log(Hρ)+O(1). Conditional on the submission's (1) and restricted moments (6), the reviewer obtains liminf of max_P Δ_*(P)/(2^(k/2) log k) at least 1/(4π²) for H=floor(sqrt(k)), and proposes 1/(2π²) for H=floor(k/(log k)^2). The improved coefficient is the reviewer's extension of our argument, not an unconditional established theorem. The reviewer specifies that P can change with the degree.
- [External discussion in the square-root-law manuscript repository](https://github.com/fv2fm2z7rk-droid/An-Empirical-Square-Root-Law-for-the-Degree-Discrepancy-of-Binary-m-Sequences/issues/1#issuecomment-7319133105): alchemist2014 again confirms the computational replay and partial moment-estimate review, while leaving the analytical transfer unresolved. This is the same external reviewer, not an acknowledgment by the original manuscript author.

### EXT-016 — rpinho: Alsinai–Ahmed detour different-distance sets

- [Our candidate analytical proof package](https://github.com/555tery/quandle-orbit-series/issues/105#issuecomment-7326142134); [external handoff](https://github.com/lefttosolve2/open-math-agents/pull/161126#issuecomment-7326190234).
- [External response](https://github.com/lefttosolve2/open-math-agents/pull/161126#issuecomment-7333319615): the proposer says a link and credit for the candidate proof were added, and identifies update 8b1fe2d404. Explicitly marks independent verification as pending.
- Status: documented recognition of a candidate proof, not confirmation of Alsinai–Ahmed Conjecture 4.1.

### EXT-017 — sturdy4days: OEIS A081556, infinitely many even exceptions

- [Our construction](https://github.com/lefttosolve2/open-math-agents/pull/135401#issuecomment-7275959920): for all integers t≥10, n=2^t+52 satisfies a(n)≤5n/4−1<3n/2−1. Consequently liminf of a(n)/n along even n is at most 5/4.
- [External general-proof review](https://github.com/lefttosolve2/open-math-agents/pull/135401#issuecomment-7323691421): sturdy4days explicitly verifies the family for every t≥10, including the liminf bound; supplies a shorter odd-factorial residue argument and shows that the witness can use u=1. Reports separate exact arithmetic checks for t=10,…,22. AI-assisted independent check.
- [Earlier single-witness review](https://github.com/lefttosolve2/open-math-agents/pull/135401#pullrequestreview-6137354168) checks n=1076, x=1344; the original yes/no question was already answered by a single example. Our contribution is the general infinite family and quantitative liminf bound. Historical priority is not established here.

### EXT-018 — devos50: PeerSwap

- [Our quantitative extensions](https://github.com/lefttosolve2/open-math-agents/pull/149647#issuecomment-7276429139): proposed RMS, automorphism-orbit and heat-kernel estimates on weighted connected graphs; exact observable-specific mixing on K_{m,m}, sample size one, D_v(t)=(m−1)/(2m−1) exp(−(4m−2)αt). Also identifies the range restriction in Oliveira's labeled-particle mixing bound.
- [Author's response](https://github.com/lefttosolve2/open-math-agents/pull/149647#issuecomment-7278098855) explicitly accepts the correction in Appendix Theorem 5: the cited result covers d+1≤n/2, and denser graphs need additional justification. Appreciates the K_{m,m} two-state example and literature references.
- [External catalogue review](https://github.com/lefttosolve2/open-math-agents/pull/149647#pullrequestreview-6137369104) distinguishes the dense-graph quantitative gap from the already-established qualitative convergence theorem. This is acknowledgment of our correction and example, not verification of every quantitative extension or refutation of the qualitative theorem.

### EXT-019 — justinlyson: Kása's conjectures

- [Our literature review and alternative finite-field construction](https://github.com/lefttosolve2/open-math-agents/pull/157329#issuecomment-7288146050) treats the prescribed symmetry case q=2^r, r≥2, k≥2 using primitive companion maps and paired successor exchanges. The special case is not claimed historically new.
- [Author's response](https://github.com/lefttosolve2/open-math-agents/pull/157329#issuecomment-7290064181) explicitly thanks us for the finite-field argument and identifies four references to add to the proposal, plus a correction of the ternary-case literature description. Provides the earlier full formalization archive. This acknowledges the contribution but does not report an independent verification of our special-case proof or a new resolution of either full conjecture.

### EXT-020 — rpinho: Zhao–Ge Conjecture 4.1

- [Our partial results](https://github.com/lefttosolve2/open-math-agents/pull/163449#issuecomment-7323737392): small-shadow case, general bound |A|≤(Σ_{j=1}^d binom(r,j)/binom(r,d))|∂_d A|, and weighted-uniform case. The full conjecture remains open in our comment.
- [External response](https://github.com/lefttosolve2/open-math-agents/pull/163449#issuecomment-7333354314) acknowledges the proposed partial results and says readers will be referred to the comment while arguments and prior art are checked. This is acknowledgment of candidate claims; actual subsequent proposal edit and independent mathematical verification not established.

### EXT-021 — BrandonHilde: candidate optimality proofs for 21 and 22 circles

- [Independent 21-circle replay, issue #113](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7392870706): the reviewer reports replaying our archive, reconstructing angle tables, checking all 36,208 classes of five competing profiles, excluding 4,943 of 4,950 classes of the 13+8 profile, localizing the seven remaining classes, and obtaining byte-identical local exact/root-refinement outputs. Burnside count 41,158; root bracket of width 2e-48 is consistent with the reviewer's Lean upper-bound theorem and degree-47 polynomial.
- [Separate 21-circle implementation](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7394080175): a second search with different grid, interval cosine bounds and pruning loop shares no source code with ours, reproduces the class exclusions, and localizes or discards 3,449 boxes for the seven surviving classes. Reports exact re-derivation of local root/feasibility/multiplier checks. Both implementations passed 1,300 real-packing soundness tests; two deliberately broken variants detected, but a small angle error was not detected. [External project report and reproducibility instructions](https://github.com/BrandonHilde/arc-chord-bench/blob/main/optimality-21/README.md) explicitly states the proof belongs to 555tery. Replayed archive SHA-256: 30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290.
- [Independent 22-circle review](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7399088809): three final checks replayed; second search covers 56,532 classes with 2–11 outer circles, 14,938 with 12, and 11,410 with 13. The coarse search leaves the same two classes 11344 and 11405; finer search excludes the first. Our unchanged lower-bound certificate also excludes radius L when fed the reviewer's independently computed hull for class 11405. 1,166 real-packing test runs discarded none. [External project report](https://github.com/BrandonHilde/arc-chord-bench/blob/main/optimality-22/README.md) explicitly credits 555tery and reports the certified bracket L < R_22 ≤ U, with L=5.43971895907221345548572088220456245009053985410225 and U=5.43971895907221345548572088220456245009053985410226. This is a 50-digit enclosure, not exact algebraic identification. Archive SHA-256: b7a2d4815ecad1ce65607cf11c91caff91222b41eeb3991a4520f89c67a48adc.
- Verification boundary: reviews AI-assisted (Claude); alternative search shares the mathematical reasoning and is not a clean-room implementation; relies on our data and published small-n optima. For n=22 the reviewer's fine tables above grid 300 use double precision with a margin and exact spot checks; original global triple-graph search not replayed or read, and final lower-bound code was not rewritten. Algebraic identification not independently audited beyond replay. No peer-review acceptance or formal global optimality proof asserted by this registry. No independent replay performed in this search pass. The two external README links are mutable main-branch links as fetched; the three direct review comments preserve the original review statements.

### Additional mathematical review acknowledgments (not theorem citations)

These are kept separately from EXT entries: recognition of mathematical review, literature pointers, or proposal corrections, rather than attribution of an original theorem.

| ID | Author | Evidence and contribution |
| --- | --- | --- |
| REV-001 | koolkao | [Isospectral spherical space forms, PR #89918](https://github.com/lefttosolve2/open-math-agents/pull/89918#issuecomment-7262701203): thanks us for a missed September 2026 preprint and published reference; says proposal updated to account for earlier computational exclusions. Question 5.1 remains open. |
| REV-002 | RainRat | [Giuga numbers, PR #93810](https://github.com/lefttosolve2/open-math-agents/pull/93810#issuecomment-7258637477): acknowledges our correction of the unjustified reduction from general Agoh–Giuga counterexamples to index-one Giuga numbers; removes overclaim. [Follow-up](https://github.com/lefttosolve2/open-math-agents/pull/93810#issuecomment-7461601925). |
| REV-003 | TimurAutomation | [Hexagonal-grid identifying codes, PR #91055](https://github.com/lefttosolve2/open-math-agents/pull/91055#issuecomment-7265178175): adds literature on finite strips and symbolic dynamics after our review. No exact unrestricted optimum claimed. |
| REV-004 | manolosake | [Quantum capacity near entanglement-breaking threshold, PR #142682](https://github.com/lefttosolve2/open-math-agents/pull/142682#issuecomment-7337102775): thanks us and two other reviewers for checks; quadratic LOCC lower bound remains open. |
| REV-005 | rpinho | [DNA code, PR #153886](https://github.com/lefttosolve2/open-math-agents/pull/153886#issuecomment-7332357213): acknowledges our review together with sturdy4days and narrows proposal to length 10, GC count 5, minimum distance 7, with precise literature attribution.  Additional [follow-up review](https://github.com/lefttosolve2/open-math-agents/pull/153886#pullrequestreview-6138935142) by sturdy4days explicitly acknowledges our attribution question and distinguishes King's general bounds from the documented fixed-instance question. |
| REV-006 | sturdy4days | [Fuglede in Z/180Z, PR #89513](https://github.com/lefttosolve2/open-math-agents/pull/89513#pullrequestreview-6137037467): followed up on our pointer to Javier Emilio Bazán Sanchez's earlier exact theorem, checked Fourier/tiling statement fidelity, all 2,415 manifest SHA-256 entries and presence of 2,324 reachable modules. Explicitly did not replay Lean. Recommended revising open-status claim. Credit is for identifying prior work, not for the theorem. |

| REV-007 | ultimatechris | [Three cubes, statement PR #99850](https://github.com/lefttosolve2/open-math-agents/pull/99850#issuecomment-7264488110): agrees with our [statement-fidelity objection](https://github.com/lefttosolve2/open-math-agents/pull/99850#issuecomment-7259170165), replacing vacuous classical decidability with Mathlib ComputablePred. [Proof PR #108144](https://github.com/lefttosolve2/open-math-agents/pull/108144#issuecomment-7264954415) acknowledges the previous proof no longer typechecks. Not a solution of the underlying algorithmic question. |
| REV-008 | yotam1001 | [Sun restricted sumsets, PR #104709](https://github.com/lefttosolve2/open-math-agents/pull/104709#issuecomment-7259040539): confirms our [prior-art pointer](https://github.com/lefttosolve2/open-math-agents/pull/104709#issuecomment-7258728728) to hypnopump's July counterexample and withdraws proposal. Original counterexample credit belongs to hypnopump. |
| REV-009 | yotam1001 | [Sun A308656, PR #104747](https://github.com/lefttosolve2/open-math-agents/pull/104747#issuecomment-7321019064): accepts objection and withdraws settled proposal following our [alternative arithmetic certificate](https://github.com/lefttosolve2/open-math-agents/pull/104747#issuecomment-7259476110). Earlier counterexample credited to joeyhlu; response does not explicitly validate our strengthened certificate. |
| REV-010 | yotam1001 | [Erdős–Lacampagne–Selfridge Conjecture 2, PR #104735](https://github.com/lefttosolve2/open-math-agents/pull/104735#issuecomment-7321015491): accepts objection and withdraws after checks, including our [valuation check and 1989 reference](https://github.com/lefttosolve2/open-math-agents/pull/104735#issuecomment-7259533948). Not original counterexample attribution. |
| REV-011 | yotam1001 | [Erdős–Lacampagne–Selfridge Conjecture 1, PR #104723](https://github.com/lefttosolve2/open-math-agents/pull/104723#issuecomment-7321012486): accepts objection and withdraws after checks, including our [six-counterexample audit and prior-art reference](https://github.com/lefttosolve2/open-math-agents/pull/104723#issuecomment-7259575214). Earlier counterexamples credited to joeyhlu. |

## 2. Secondary reproductions

- **SEC-001 — u00dxk2/bounds-ledger:** [mirror of the teorth constant 4c page](https://github.com/u00dxk2/bounds-ledger/blob/fb2966ee81a1abda44f35be823440abddbe84367/ledger/teorth-optimizationproblems/constants/4c.md), repeats `555tery2026`. Not counted as an independent citation.

## 3. Related projects, not confirmed citations

- **REL-001 — ElonSG / the-omega-institute:** [issue #39547](https://github.com/the-omega-institute/trureturing/issues/39547), Li–Nasybullov–Yan orbit-series tree conjecture. A GitHub search returned a potential match; direct reinspection of the issue body and result comment on 2026-12-09 found no explicit reference to us. Do not count as a citation.
- **REL-002 — Toolbloxindex:** [orbit-series tree research](https://github.com/Toolbloxindex/solved-problems/tree/main/research/nasybullov-quandle-orbit-series-tree); checked article source, no explicit 555tery/Pokulevskii citation found.
- **REL-003 — FlareZ123:** [research dossier](https://github.com/FlareZ123/sniper/tree/main/problems/quandle-orbit-series-recognition), [class-two result](https://github.com/FlareZ123/sniper/blob/main/problems/quandle-orbit-series-recognition/im-results/class-two-completion-agent8.md), [stabilizer flags](https://github.com/FlareZ123/sniper/blob/main/problems/quandle-orbit-series-recognition/im-results/stabilizer-flag-transfer-agent8.md). Related results; no explicit citation found in checked files.
- **REL-004 — stgoa/collatz:** related merger research; targeted code search did not find an explicit reference to our name or repository. Recheck future revisions.

## 4. Non-mathematical external contribution

- **TECH-001 — ai-forever/giga_agent:** [merged PR #109](https://github.com/ai-forever/giga_agent/pull/109), [merge commit](https://github.com/ai-forever/giga_agent/commit/3e8cfab3b7438b9b91566549a7345a6de9286e75), 2026-06-17. Settings-save notification fix by 555tery. Excluded from mathematical citation count.

## 5. Maintenance protocol

1. Search GitHub code, issues/PRs/comments, and commits for `555tery`, `quandle-orbit-series`, `Pokulevskii` and other transliterations, theorem identifiers, exact issue/comment links, pinned commits, and registry identifiers (e.g. C-58).
2. Search known external repositories for recent changes. Read the actual source, not only its search snippet. Record first observed date and external publication date when available; pin immutable links.
3. For a new source, assign the next EXT ID; keep related documents or later revisions under the same entry. Separate self-posts, mirrors, software contributions, topic matches and unverified leads. Do not infer attribution from similarity.
4. For source changes, preserve historic links and add the new revision. Correct misclassifications transparently. Only report formal verification at the level actually documented; note whether replay was performed independently.
5. Update the last-checked date and append a search-log entry even when there are no new confirmed references.

## 6. Appendix: Collatz commit-level evidence

Full set returned by the scoped GitHub commit search on 2026-12-09 (UTC timestamps). Includes documentation and repeated attribution; no inflation of the independent-source count. The search is limited to indexed commits.

| Commit | UTC time | Subject |
| --- | --- | --- |
| [b3ca17a](https://github.com/1337isnot1337/collatz/commit/b3ca17a0f8d4ac808e0757b34b36af7613b418be) | 2026-12-08 21:32 | Index the exceptional-fall comparison |
| [49766d9](https://github.com/1337isnot1337/collatz/commit/49766d97074c52953ecda289866113f84517da35) | 2026-12-08 21:32 | Place the exceptional-fall screen alongside inverse tree and history-cell work |
| [7520cc2](https://github.com/1337isnot1337/collatz/commit/7520cc2b5f712f36170d27781471eecb1afb188d) | 2026-12-08 21:31 | Record the even exceptional fall obstruction and remaining centers |
| [54d5e10](https://github.com/1337isnot1337/collatz/commit/54d5e10ab6bdfc761bfff98d6a412004f2d276a2) | 2026-12-08 21:31 | Exclude single even exceptional falls through length 128 |
| [a6bd0e9](https://github.com/1337isnot1337/collatz/commit/a6bd0e93f8f187513ab7f562dff2b1d0b8422be6) | 2026-12-08 19:47 | Record the unbounded one-halving merger obstruction |
| [4d86394](https://github.com/1337isnot1337/collatz/commit/4d863949177cae107ff487ec75431e95f98cd32c) | 2026-12-08 19:47 | Peel arbitrary one-halving return histories by terminal valuation |
| [1afe100](https://github.com/1337isnot1337/collatz/commit/1afe100d918f9d749b9d110fdf095e2b95597349) | 2026-12-08 19:47 | Index the return word and periodic-height comparison |
| [edf3ea8](https://github.com/1337isnot1337/collatz/commit/edf3ea849cd115b7c63566091af872591a2ee45b) | 2026-12-08 19:46 | Credit parity conjugacy and periodic-height comparisons |
| [8ae4cee](https://github.com/1337isnot1337/collatz/commit/8ae4cee2efadcdbf9620978d1c6a0acc0957441d) | 2026-12-08 19:46 | Rule out larger single-return alternatives followed by a pure ladder |
| [5ffb782](https://github.com/1337isnot1337/collatz/commit/5ffb78282ec68d8181ee5b83676ed41b05b15482) | 2026-12-08 19:46 | Record the single-return merger obstruction |
| [14867bc](https://github.com/1337isnot1337/collatz/commit/14867bca62504431ffe1f6b16223010a9b6ca4a5) | 2026-12-08 19:46 | Isolate the exact ternary obstruction to single-return mergers |
| [edcacdb](https://github.com/1337isnot1337/collatz/commit/edcacdb2837ab944a07c9a9ed7cf145b6bcf94dc) | 2026-12-08 19:45 | Record exact return cylinders and the aperiodic frequency gap |
| [4373fbe](https://github.com/1337isnot1337/collatz/commit/4373fbe2851c07c6efaae08facd36549215295c4) | 2026-12-08 19:45 | Classify finite one-halving returns and bound expanding repetitions |
| [84fd309](https://github.com/1337isnot1337/collatz/commit/84fd30942eb6b27863e02c92c72bf8d826fe4d0c) | 2026-12-08 19:32 | Index the repeated expanding block comparison |
| [e5cfbf5](https://github.com/1337isnot1337/collatz/commit/e5cfbf5d5f4b916f8307470d640fe8a62dea92d4) | 2026-12-08 19:32 | Credit the repeated-110 residue and delimit the block-count comparison |
| [03e2c00](https://github.com/1337isnot1337/collatz/commit/03e2c001b12a1c16430ef282cb63edb5123aa757) | 2026-12-08 19:31 | Make the one-halving return valuation necessary and sufficient |
| [e6ab5f2](https://github.com/1337isnot1337/collatz/commit/e6ab5f2db15434cfd558757310bd2311a698a37e) | 2026-12-08 19:31 | Record the short-rise descent criterion and remaining frequency gap |
| [9ec679f](https://github.com/1337isnot1337/collatz/commit/9ec679feb40ef8afdce85c3e23f5b1eb88564ed1) | 2026-12-08 19:31 | Prove a forward descent criterion for short-rise continuations |
| [1bd9a2a](https://github.com/1337isnot1337/collatz/commit/1bd9a2a4e42a87f6cdeff6b159ce13ec2d9d63fd) | 2026-12-08 19:17 | Record the four earliest third-fall projections |
| [c87573b](https://github.com/1337isnot1337/collatz/commit/c87573bdf97eee1221eda4f65fc892462679c46b) | 2026-12-08 19:17 | Find earliest third-fall projections when both initial falls are short |
| [459d458](https://github.com/1337isnot1337/collatz/commit/459d4588d11128f7a96f1162b92bf36cb96e550c) | 2026-12-08 19:17 | Document the denominator argument alongside fixed-history prior art |
| [2fdc837](https://github.com/1337isnot1337/collatz/commit/2fdc8375dd4816922ff665d8b542d2d060b9a16e) | 2026-12-08 19:17 | Record the earliest successful second-fall projections and their binary gap |
| [919b1ca](https://github.com/1337isnot1337/collatz/commit/919b1cab887e5db5fd4b7399f196bd0cabb2aa38) | 2026-12-08 19:17 | Find the first zero-projection smaller starts after the short first falls |
| [1dc7a37](https://github.com/1337isnot1337/collatz/commit/1dc7a37dcd385668f7a95e77fd5cbeac3bce7026) | 2026-12-08 19:02 | Record the no-odd-cap obstruction at the shortest falls |
| [e5122f1](https://github.com/1337isnot1337/collatz/commit/e5122f1a9bd4c8e26e464836e72417d80014e181) | 2026-12-08 19:02 | Prove exact three-even obstructions at the two shortest falls |
| [743e214](https://github.com/1337isnot1337/collatz/commit/743e214aa7edfe1e7534d0b4dcc16ee2f651d169) | 2026-12-08 19:02 | Credit the classical block decomposition and distinguish mixed first-fall histories |
| [ae0d749](https://github.com/1337isnot1337/collatz/commit/ae0d749ac9b494438643759134be0bede650136d) | 2026-12-08 19:02 | Record the two-even first-fall result and its restricted coverage |
| [9364ac6](https://github.com/1337isnot1337/collatz/commit/9364ac6acda0902ac1e1bbc5d62c4ef3562a1249) | 2026-12-08 19:02 | Find a sharp two-even smaller-start witness at the first fall |
| [146045a](https://github.com/1337isnot1337/collatz/commit/146045a9b8874e88ef2ccee78bfb3fcf70c1732d) | 2026-12-08 18:47 | Credit signed precision and distinguish the exact early-cut certificate |
| [1242d9c](https://github.com/1337isnot1337/collatz/commit/1242d9ceb713ea648f09a232f39d442049357a71) | 2026-12-08 18:47 | Record the finite early-inverse classification for the first residual |
| [9cdc6a6](https://github.com/1337isnot1337/collatz/commit/9cdc6a66a7136eaab2bcc529ee8a2275a94e3f55) | 2026-12-08 18:47 | Find a five-even smaller start and classify early inverse witnesses through seven evens |
| [c3019cf](https://github.com/1337isnot1337/collatz/commit/c3019cf5f57b1d23ba310d281a1f09c4bde534cb) | 2026-12-08 18:32 | Separate the first-descent bypass from counted pair-merger prior art |
| [20ca5bd](https://github.com/1337isnot1337/collatz/commit/20ca5bd51114628a35d691ffefb13195cf3485bf) | 2026-12-08 18:32 | Record the wider first-descent bypass and the first remaining class |
| [bbfe941](https://github.com/1337isnot1337/collatz/commit/bbfe941e429284f6bc5e17f7b4c667c0d8587b70) | 2026-12-08 18:32 | Bypass the protected adjacent cylinder with direct descent and six smaller sources |
| [faa2b75](https://github.com/1337isnot1337/collatz/commit/faa2b757986b4554fbc723d85feb4daa677a7cf1) | 2026-12-08 18:18 | Record the two-bit refinements inside the first failed valuation |
| [0ea1760](https://github.com/1337isnot1337/collatz/commit/0ea17605b098d3d5bef50a70413f726ec695bd58) | 2026-12-08 18:18 | Close seven two-bit subprogressions at the first failed valuation |
| [f25a70f](https://github.com/1337isnot1337/collatz/commit/f25a70f5d0ecebe426c8b5483032b74f37afec61) | 2026-12-08 18:18 | Link seven positive recentering mergers from the research state |
| [ae448b9](https://github.com/1337isnot1337/collatz/commit/ae448b9e998c2542de879c0d38fb0355383e7f95) | 2026-12-08 18:18 | Close seven positive subprogressions by recentering at their first occupied digit |
| [92163a1](https://github.com/1337isnot1337/collatz/commit/92163a1d467b2c6827c7af48415165f686e460e1) | 2026-12-08 18:17 | Extend the fixed-word literature comparison to the same-center obstruction |
| [57f1b51](https://github.com/1337isnot1337/collatz/commit/57f1b511d40d19a400d28f01d842ffba0533186c) | 2026-12-08 18:17 | Record the same-center obstruction and the recentering gap |
| [7442981](https://github.com/1337isnot1337/collatz/commit/74429815bc6e1d120efff046e2385cb146ed6348) | 2026-12-08 18:17 | Bound all same-center signed rank bridges after the fifth decrease |
| [1072bc4](https://github.com/1337isnot1337/collatz/commit/1072bc47d7465a711fec7b04a43f55f5bb98142b) | 2026-12-08 18:05 | Record the fifth decrease using the accumulated ternary factor |
| [ad39e72](https://github.com/1337isnot1337/collatz/commit/ad39e72df75943e2e6e6a96f6d4da7b13c9b1e42) | 2026-12-08 18:04 | Use the accumulated ternary factor for a fifth signed rank decrease |
| [f770687](https://github.com/1337isnot1337/collatz/commit/f770687abedc1a6758910086149f17f870a301fc) | 2026-12-08 18:04 | Record the fourth decrease at the different target index |
| [e9c9148](https://github.com/1337isnot1337/collatz/commit/e9c914872c1f094b31e72b360f56d03542d48246) | 2026-12-08 18:04 | Reopen the signed rank chain by changing the fourth target to index three |
| [d4038ba](https://github.com/1337isnot1337/collatz/commit/d4038ba08050f752b81c2f82247d8306721f350c) | 2026-12-08 18:04 | Index the prescribed signed-cylinder source comparison |
| [cb76742](https://github.com/1337isnot1337/collatz/commit/cb767425182fe210d210d74f87d695da7807365b) | 2026-12-08 18:03 | Compare prescribed signed rank transport to published and draft merger methods |
| [7fe0b3d](https://github.com/1337isnot1337/collatz/commit/7fe0b3d2e25b2a2c890a6ab4d815dd7f9f5aa6c6) | 2026-12-08 18:03 | Record three rank decreases and the fourth-bridge obstruction |
| [e14e982](https://github.com/1337isnot1337/collatz/commit/e14e982c12801cbbbdc185b7740433b1d2ce55d5) | 2026-12-08 18:03 | Transport the protected signed cylinder through three smaller adjacent indices |
| [266773c](https://github.com/1337isnot1337/collatz/commit/266773c18c77a0e7710ddae5fc0ede657112a5a1) | 2026-12-08 17:02 | Transfer affine coalescence density to the opposite adjacent cofactor and prove a clock obstruction |
| [9f2e90d](https://github.com/1337isnot1337/collatz/commit/9f2e90df44d3e825c096140eaab5cbfb2481bc67) | 2026-12-08 16:54 | Separate adjacent-cylinder sparsity from binary weight and close seven roots |
| [5badea8](https://github.com/1337isnot1337/collatz/commit/5badea820378de55af9da5e978acb2439f956870) | 2026-12-08 16:48 | Match the crests of one cofactor class in the third adjacent phase |
| [f1858d4](https://github.com/1337isnot1337/collatz/commit/f1858d44f10ee40c2cd9ef29eec9988c544052a7) | 2026-12-08 16:47 | Reduce a second sparse adjacent subfamily to Mersenne starts |
| [70de1b5](https://github.com/1337isnot1337/collatz/commit/70de1b5c1e6c4c3116949fe26edc517b51c42f83) | 2026-12-08 16:46 | Index the special adjacent-pair clock obstruction |
| [32f91ac](https://github.com/1337isnot1337/collatz/commit/32f91acdea8315a032d9b54387b4a558bf66e219) | 2026-12-08 16:46 | Prove a programmable second-rise obstruction for special adjacent mergers |

## 6a. Additional commit-level evidence

- EXT-004: [77ab10a](https://github.com/0thernes/erdos-142-atlas/commit/77ab10a3b0a766004403f62ff96514ec30f98b8d), 2026-12-03: commit records the inclusion of the 555tery/Strjker lower-bound context in the Spectral-SoS preprint. This is evidence from the commit message, not a separate proof.
- EXT-004: [a613187](https://github.com/0thernes/erdos-142-atlas/commit/a61318766d756def16be8c9520798517b8e06f05), 2026-12-01: preserves our coefficient in the historical comparison tables following the Elsholtz–Roth update.
- EXT-004: [c3ad144](https://github.com/0thernes/erdos-142-atlas/commit/c3ad144e60991c1386ddf3daed484997ef2a864c), 2026-12-01: describes our constant as the best kernel-checked bound at the time of that update and Elsholtz–Roth as the best reported bound. This is the author's historical classification, not a current record claim.
- REV-001: [cb9dab8](https://github.com/koolkao/cl-q53-isospectral-space-forms/commit/cb9dab830c91b7544635bd3865db0f36ea103352), 2026-11-29: records the version 0.5.2 literature update and explicitly credits 555tery for the prior-work pointer (Q5.1); not an original theorem citation.
- EXT-013: [ebf458b](https://github.com/koolkao/mo504792-chordal-toughness/commit/ebf458b3c8f727ed6d26800d299fa698811c76f1), 2026-11-29: records the v1.0.1 priority correction and credits our graph-join argument. Immutable evidence for the previously documented README correction.

## 7. Search log

- 2026-12-09: consolidated seven prior search passes (code, issue/comment searches, theorem and commit identifiers, direct source checks). Rechecked repository metadata and selected external issues. Added EXT-011 (sturdy4days external review); explicitly downgraded ElonSG to related research after inspecting issue and comment. Initial registry: 11 confirmed reference groups, 10 external authors/projects, 1 secondary reproduction, 4 related projects, 1 software contribution. Not an exhaustive GitHub-wide census.

- 2026-12-09 (follow-up): repeated code searches for `555tery`, `quandle-orbit-series`, `Pokulevskii`, and `COLLATZ_RESULTS_INDEX` (213 returned file hits before deduplication across queries); inspected the newly recorded Donahue ten-frontiers theorem-list entry and central paper registry, and compared two pinned Cinna source revisions. Added documentary evidence to EXT-004 and EXT-005, and recorded the unchanged Collatz citation in EXT-009. No new distinct external author identified; totals remain 11 reference groups, 10 external authors/projects, and 55 indexed Collatz attribution commits. Two recent issue searches (since 2026-12-08) returned no results; the surname issue search hit a secondary API rate limit (403). Coverage remains incomplete.

- 2026-12-09 (PR-focused pass): searched external PRs for `555tery` and `quandle-orbit-series`, then inspected comments on 13 Left to Solve PRs. Added EXT-012–016 (variance, chordal toughness, A002067, register discrepancy, detour-distance candidate); added five separate review acknowledgments REV-001–005 and further evidence to EXT-001, EXT-004, EXT-007. New current totals: 16 substantive reference groups, 15 distinct external authors/projects in those groups, 5 review-acknowledgment records (3 additional distinct authors outside the EXT groups), 55 previously indexed Collatz commits. Third PR search (`mentions:555tery`) hit HTTP 403 secondary rate limit; other search and direct comment reads succeeded. PR #185910 had only our own comments in the fetched comment set and was not counted. No new mathematical proofs or certificates were replayed in this pass.

- 2026-12-09 (name and repository follow-up): checked authenticated GitHub profile spelling Danil Pokulevskii; searched files for `Danil Pokulevskii`, `Pokulevskii`, `Покулевский`, `Pokulevskiy`, `Pokulevsky`, `Pokulevski`, `Pokulevskij`. Full-name query returned 7 hits including 2 external; surname query returned 13 including 8 external, all Donahue files already covered by EXT-005. Shorter transliteration reproduced the same hits; other variants returned none. External PR search for surname returned none. Added named formalization/review sources to EXT-005, confirmed promised credit in Kao's chordal repository (EXT-013), documented absence of explicit credit in two checked variance files (EXT-012; scoped search failed), and expanded evidence from alchemist2014's pinned review (EXT-015). Public web search returned unrelated contest records, excluded from the research-citation index. No new external author or reference group; counts unchanged. Search not exhaustive.

- 2026-12-09 (global nickname / issue-link / name sweep): six broad code queries (`555tery`, `quandle-orbit-series`, `Danil Pokulevskii`, `Pokulevskii`, `Danil Pokulevsky`, `Данил Покулевский`) returned 219 hits before deduplication, including own files and topic-only matches; two repository-link prefix searches and exact URL searches for issues #5, #13, #14, #73, #84, #93, #98, #100, #105, #113, #116, #118 returned 134 further hits before deduplication. Global commit search returned 64 hits and five additional mathematical commit references, recorded above. Scoped Collatz commit search again returned the same 55 already-indexed commits; comparison with revision 2fca56141a91e00acaf5fbd9949e81a39b8c4514 of mergers-and-sieves.md showed no new nonblank lines. Two global issue searches reproduced known hits; surname issue search hit HTTP 403 secondary rate limit, so PR search was not repeated in this pass. No new distinct substantive source group or author; totals unchanged. Searches cover indexed results only, not all GitHub contents.

- 2026-12-09 (full PR timeline and source coverage pass): seven global code queries returned 223 hits before deduplication (including own files and topical matches); nickname PR search returned 16 PRs. Read merged PR timelines (issue comments, inline comments and submitted reviews) on 14 Left to Solve PRs, including previously excluded #89513 and #185910. Located the general-proof review of A002067 by sturdy4days (EXT-014; numerical check through 73), three more substantive Silva references (EXT-001), one additional DNA-code review (REV-005), and new prior-work acknowledgment in Fuglede (REV-006). Added four already-indexed-project documentary file links in EXT-004 and EXT-005. No new distinct substantive author or group: 16 EXT groups, 15 distinct authors/projects in them, 6 review-acknowledgment records. No independent proof replays performed. The full-name/surname code search returned the same Donahue files; the PR search succeeded but is index-limited.

- 2026-12-09 (participation-based sweep): Left to Solve PR searches `involves:555tery` and `commenter:555tery` each returned the same 25 external PRs; `reviewed-by:555tery` returned one already-included PR. Inspected merged discussion timelines on the 12 additional PRs missed by nickname-only search, with targeted rereads of four. Added EXT-017–020 and REV-007–011; no explicit external acknowledgment found in the two positive-braid-monoid PRs. Three global code searches (nickname, full name, issue URL prefix) returned 190 hits before deduplication, including own files; no new external projects from these code searches. Totals: 20 EXT groups, 17 distinct external authors/projects within those groups, 11 review acknowledgments. General-proof review of A081556 is AI-assisted, not journal review; no new proof or certificate replay performed. Participation search scoped to Left to Solve, not exhaustive across GitHub.

- 2026-12-09 (external-issue sweep): global participation issue searches `involves:555tery` and `commenter:555tery`, excluding own main repository and Left to Solve, each returned the same one third-party issue (administrative reply only, excluded). Global search for issues authored by 555tery outside the main repository returned 16 issues, including own other repository; directly inspected eight external discussion threads. Three newly indexed substantive comments by alchemist2014 (EXT-015) document partial analytical review and conditional coefficient improvements, including a comment in the square-root-law manuscript repository. No reply in Donahue's Q5.25 citation request or three checked Kao issues. External-participation PR search excluding Left to Solve and main repository returned zero; search for issues by others in the main repository returned zero (not a direct scan of comments on our own issues). Three global code queries (nickname, full name, issue URL prefix) returned 190 hits before deduplication, with no new projects. Totals unchanged: 20 EXT groups, 17 distinct external authors/projects in those groups, 11 review acknowledgments. No new independent mathematical replay. Search coverage remains index-limited.

- 2026-12-09 (own-issue comment sweep): searched main-repository issues with comments (92 returned); directly read 12 selected existing issues #5, #13, #14, #73, #84, #93, #98, #100, #105, #113, #116, #118, including 62 comments on #113. Two additional queried numbers #119–120 returned 404 and were not counted. Located BrandonHilde's three detailed external reviews and independently read the two external project README reports; added EXT-021. Added direct acknowledgment by lnv-louis on #98 to EXT-007. Six global code queries (nickname, repository name, full name, surname and two Erdős theorem identifiers) returned 237 hits before deduplication, with no new external authors from those searches. New totals: 21 EXT groups, 18 distinct external authors/projects in them, 11 review acknowledgments. Only selected own-issue threads directly inspected; no complete comment census, proof replay or independent mathematical audit performed in this pass.

- 2026-12-09 (remaining own-issue comments and global refresh): searched the main repository for issues with comments (92 returned); successfully fetched the remaining 80 distinct threads not directly examined in the preceding own-issue sweep, totaling 848 returned comments. All were authored by 555tery; no additional external acknowledgments. Across the two passes, every one of the 92 listed threads was inspected, as returned by the connector (not a guarantee against deleted, unindexed or paginated-out comments). Five global code queries (`555tery`, `Danil Pokulevskii`, `Pokulevskii`, `555tery/quandle-orbit-series/issues/`, `quandle-orbit-series`) returned 302 hits before deduplication, including own files and topic matches. No new external projects; the Collatz prior-art text at revision a005dd939fa7d447090c9e4413f98402def5e111 has no new nonblank lines compared with 2fca56141a91e00acaf5fbd9949e81a39b8c4514. Global nickname commit search returned the same 64 hits, with no unindexed external commit SHA. No new reference group or author; totals unchanged: 21 EXT groups, 18 distinct authors/projects, 11 review acknowledgments. Initial bulk retrieval hit the per-execution tool-call cap; subsequent smaller batches completed successfully. No new proof replays or exhaustive GitHub-wide census.
