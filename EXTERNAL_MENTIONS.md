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

Eleven reference groups, ten distinct external authors/projects (EXT-004 and EXT-005 share an author). This is a count of identified sources, not of independent peer-reviewed citations.

### EXT-001 — igor9silva: Erdős 142

- [Research handoff, explicit attribution of upper and lower strategies](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7260555727), 2026-11-29: “The upper and lower strategies are due to @555tery in research logs 9 and 11.” The result is D(p) = Θ(p/ln p) along the primes, where D(p) is the first unrestricted increase above (p−1)^2. The same comment acknowledges our independent endpoint-budget and p=29,31,37 studies.
- [Two-sided proof and attribution](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/adaptive-upper.md); [Lean theorem](https://github.com/igor9silva/open-math-agents/blob/d6daa9b524bfafebc25fcf1b134e06305f833095/research/erdos142/prime-row-rigidity/lean/OrdemDaEsperaNosPrimos.lean).
- [Original logs 9](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649) and [11](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925).
- [Further reuse of our shifted-progression argument](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7265924160), 2026-11-30; [our log 7](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263391318).
- [Earlier handoff / reciprocal use of repair lemmas](https://github.com/lefttosolve2/open-math-agents/issues/16019#issuecomment-7253744616). [All-primes Maran theorem](https://github.com/igor9silva/open-math-agents/blob/c52463464a5ed25c8c7877ba0007849eff0a6739/research/erdos142/prime-row-rigidity/lean/ConjecturaDeMaran.lean).

Status: external author reports Lean and leanchecker verification; not independently replayed for this registry.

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

Verification caveat: the original Cairn upload failed in its pinned environment; the later corrected revision is the one reported replayed. Some dossier lanes still classify the claim as reported/partly verified; [conflict register](https://github.com/0thernes/erdos-142-atlas/blob/9cb3ee91a9c1da3fe4e3defa05c9cd80ec6c29b8/research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/95_conflicts_register.md). This is not a peer-review decision.

### EXT-005 — 0thernes: named references to rack and packing research

- [Quadirectional conduit README](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/README.md) explicitly anchors its research to Danil Pokulevskii's issues #5, #13, #14, #93, #113.
- [BibTeX entry Pokulevskii2026](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/paper/refs.bib); [article source](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/paper/main.tex); [statement-fidelity audit](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/lean/STATEMENT_FIDELITY.md); [literature search](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/docs/LITERATURE_SEARCH.md).
- [TropicalDominance.lean](https://github.com/0thernes/quadirectional-topological-conduit/blob/fcc8698a9196d55757506fe2d15e74f3c9dfb086/lean/QuadConduit/TropicalDominance.lean) names Pokulevskii and issue #113. Reports same-radius multistep dominance and cross-radius obstruction; global packing optimality remains open.
- Other discussed topics include rack kink-orbit fibres, derived rack separation, BCNW Q5.7 sharpness. [Research archive](https://github.com/0thernes/0thernes-research-archive/blob/1984b5fad8ca7977d8bb39e69536516aa4168e8b/README.md).
- [Related quandle frontier glossary](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/60e2135fa0c9074486d839fd8d5c3f196309de3c/docs/glossary.md) describes BCNW Q5.25 part 2. This specific glossary entry is thematic overlap, not itself an attribution; verify theorem-by-theorem priority before making a stronger claim.

### EXT-006 — mvanhorn: beat-alphaevolve

- [Geometric construction README](https://github.com/mvanhorn/beat-alphaevolve/blob/dbb6979f2f8b2b7424c89ee51ee9296e32f93aa3/c4c_behrend_optimal/README.md) places 555tery (Nov 2026), area 73/250 and base-2 constant 2.665303, in the comparison of prior bounds.
- Reports its own area 5/(12+2√6) ≈ 0.295876. This is a citation/comparison, not proof of dependence or correctness of the new construction.

### EXT-007 — lnv-louis: Gillibert fair traversal

- [Literature review](https://github.com/lnv-louis/math/blob/e546efe05179ea92f1a81ddd5cebc92ffc6b7ca0/programs/gillibert/LITERATURE.md); [novelty audit](https://github.com/lnv-louis/math/blob/e546efe05179ea92f1a81ddd5cebc92ffc6b7ca0/programs/gillibert/NOVELTY.md), 2026-12-01; [manuscript bibliography, Tery](https://github.com/lnv-louis/math/blob/e546efe05179ea92f1a81ddd5cebc92ffc6b7ca0/programs/gillibert/paper/pgroups.tex).
- Recognizes public claim of the full order-p³ case in [issue #98](https://github.com/555tery/quandle-orbit-series/issues/98), 2026-11-30 08:28 UTC, approximately 19 hours before this program's first p³ proof. Also recognizes the class-two exponent-p family with |G'|=p for p≥5.
- Explicitly restricts novelty claims for its p³–p⁵ results and higher-order families to cases outside our earlier public claims. Distinguishes public priority from verified correctness; reports Lean-verified components, not complete graph-level formalization.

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

External derivations may be independent of our generation equality. None of these references establishes Collatz or validates every statement of our index.

### EXT-010 — BhavJain07: Kourovka 20.51

- [Novelty audit](https://github.com/BhavJain07/open-problems-results/blob/f199c5fa3c9b6c5e9637452087dd71bd64f2faf5/results/kourovka-20.51/audit/AUDIT.md).
- Names [our issue #73](https://github.com/555tery/quandle-orbit-series/issues/73), dated 2026-11-27, in its account of known partial results for odd-order groups and conjugacy class counts.
- Citation of discussion; not a claim that every cited result is ours.

### EXT-011 — sturdy4days: independent AI-assisted review of cubic trace rigidity

- [External review comment](https://github.com/koolkao/lauret-linowitz-highest-volume/issues/1#issuecomment-7462647316): “I independently checked the cyclotomic-unit and coefficient arguments. They prove Conjecture 5.7 as stated, including the claimed extension to $q=7$.” The reviewer expressly identifies this as an AI-assisted review of @555tery's written proof.
- [Original conjecture](https://github.com/koolkao/lauret-linowitz-highest-volume/blob/4f7811ba127df85ed84397d10bbe0d382e8217c0/NOTE.md#L405); [our external proof issue](https://github.com/koolkao/lauret-linowitz-highest-volume/issues/1); [our original log](https://github.com/555tery/quandle-orbit-series/issues/100#issuecomment-7274827208).
- This establishes a documented external review of the subgroup-order-three branch; it does not settle all of Lauret–Linowitz Q4.10. The self-authored issue itself is not a separate independent citation.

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

## 6. Search log

- 2026-12-09: consolidated seven prior search passes (code, issue/comment searches, theorem and commit identifiers, direct source checks). Rechecked repository metadata and selected external issues. Added EXT-011 (sturdy4days external review); explicitly downgraded ElonSG to related research after inspecting issue and comment. Initial registry: 11 confirmed reference groups, 10 external authors/projects, 1 secondary reproduction, 4 related projects, 1 software contribution. Not an exhaustive GitHub-wide census.
