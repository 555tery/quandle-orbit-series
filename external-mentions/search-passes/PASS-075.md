# PASS-075 — quandle citation chronology, general packing formalization and OEIS proof provenance

Date: 2026-12-18 (local). Type: Search.

## Preparation

Read current EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-074, PASS-073, PASS-072, PASS-044, PASS-051, PASS-038, EXT-024, EXT-005 and EXT-021 (including its PASS-052 notes). Baseline main 849007ca0916a2075be6dd7381da440fdccd0456; 74 evidence records, 14 primary research-use groups / 13 external identifiers. Target the provenance and downstream proof use of two previously recorded authors rather than repeat the recent Behrend and exact-Hexagon-title sweeps.

## Public and alternative web searches

Queries submitted (slow search):
- "arc-chord-bench" "optimality" -site:github.com
- "36,208" "packing" circles
- "5.439718959072213455" packing circles
- "30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290"
- "principal orbit stabilization" "undecidable" quandle
- "terminal quandle orbit" hyperbolic
- "Dugongue" "conjugation quandles" -site:github.com
- "orbit stabilization" quandle "Turing" December 2026
- "Pokulevskii" quandle site:hal.science OR site:arxiv.org OR site:researchgate.net
- "Покулевский" упаковка 21 22 окружностей
- "full-turn rule" "circle packing"
- "packable_iff_loops" Lean
- "arc-chord-bench" "Brandon Hilde"
- "circle packing" "positive loops" "radial"
- "Pokulevskii" "circle packing" site:packomania.com OR site:mathoverflow.net OR site:math.stackexchange.com
- "quandle" "normal closure tower" site:mathoverflow.net OR site:math.stackexchange.com
- "Undecidable stabilization" site:zenodo.org OR site:aixiv.online OR site:hexagonmath.org
- "quandle" "stabilisation" "Pokulevski"
- "квандлы" "нормального замыкания" "Покулевский"

Fast search:
- circle packing nor-git October 2026 verification 15 16 17 18 20 proof
- "A023393" "packing" "27" "118" Lean
- "arc-chord-bench" site:gitlab.com OR site:codeberg.org OR site:archive.softwareheritage.org
- "Undecidable stabilization in conjugation quandles" site:gitlab.com OR site:codeberg.org OR site:archive.softwareheritage.org

Returned own first preprint, the separate Nasybullov seminar and orbit-series-tree paper, unrelated Russian surname hits, historical packing references, and adjacent Hexagon mathematics. Directly opened [Xuyang Peng's 13-page PDF, Hexagon 2612.02542v1](https://hexagonmath.org/pdf/2612.02542v1), *Undecidability of smoothability for topological four-manifolds*: first page and related-work passage identify a different reduction via recursively inseparable word sets, spin surgery and finite quotients. PDF page-root text search for quandle/Pokulevskii returned no matches; do not infer a second-order dependence from undecidability or normal closures. Abstract landing page could not be opened. Not a full proof audit. Search for specific independent implementations on GitLab/Codeberg/Software Heritage yielded no matching candidate in returned results; domain filters are not full platform API searches.

Direct opens of nor-git.pages.dev/circle-packing/ and BrandonHilde's hosted tool failed. Alternative indexed [nor blog, October 11, 2026](https://nor-blog.pages.dev/posts/2026-10-11-circle-in-circle-packing-15-20/) opened via text find, lines 64–78, and explicitly describes angle bounds, Floyd–Warshall longest paths, cycle exclusion and quantitative rigidity, applied to n=15,16,17,18,20. It predates the December candidate 21/22 proofs. [Packomania table](https://www.packomania.com/cci/cci.html) opened, last update 30 Nov 2026, no surname match; no inference from matching known radii. [OEIS A023393](https://oeis.org/A023393) indexed text identifies seven conjectural entries for integer radii 6–12; direct text find on OEIS failed. [Leaps in Bounds unverified catalogue](https://leapsinbounds.org/unverified/) no surname match; 21/23 string hits concern square/triangle packing rather than a disk. No new catalogue adoption from those checks.

## EXT-024 — actual first source revision and descendants

- **Original source chronology recovered (PASS-075, checked 2026-12-18):** [file-creation commit 7915f934](https://github.com/Dugongue/MathProofs/commit/7915f9341f76a0e19993b333c1e5f9ec64803d52) records both Git author and committer time 2026-12-12 10:59:19 UTC, author field "MathProofs Shielded Contributor". REST changed-file metadata marks ManinGanzHexagonPaths/Topology.md as added (128 lines). The [first source version, lines 7–20](https://github.com/Dugongue/MathProofs/blob/7915f9341f76a0e19993b333c1e5f9ec64803d52/ManinGanzHexagonPaths/Topology.md#L7-L20) already explicitly names Pokulevskii, Hexagon 2612.01373v1, Proposition 3.2 and Theorem 4.2, and states Theorems A–C. Its blob b35daa8aa4b0873add927eba6cdf576627b52ef3 is identical to the file retrieved at current main 620072b0bc75bc6c8ab6ecd092332f9d22dcc7b0 (17 Dec 23:39:40 UTC). This establishes the repository-recorded creation date on the same calendar day as the cited preprint, not the exact public posting time or identity of the contributor. No new theorem, independent group or proof replay. Three subsequently published research notes on logical compactness and tensor algorithms were screened; no specific dependency on this quandle work was found.

Path-specific commit history returned only that file-creation commit, and commit-level changed-file listing marks it added. The current main directory listing of ManinGanzHexagonPaths has the same blob and identifies eight files. Whole recursive MathProofs tree request twice failed with Transport closed; actual directory listing and path-level reads were available. Current repo metadata returns 0 forks, not a census of independent copies. Latest 15 commit summaries retrieved (Dec 17), including:
- b7ce4ce7d42fd4b85f0f04533ebdd4deb9dd6730, *Finite decision rules from logical compactness*: [README](https://github.com/Dugongue/MathProofs/blob/620072b0bc75bc6c8ab6ecd092332f9d22dcc7b0/LogicCompactness/README.md), [Lean](https://github.com/Dugongue/MathProofs/blob/620072b0bc75bc6c8ab6ecd092332f9d22dcc7b0/LogicCompactness/LogicCompactness.lean) read; explicitly starts from aiju's EFOC compactness and EngineCoverage, not an algorithm deciding quandle stabilization.
- 2f4a83e2b7f5b55d727de2d23b86aa1bca16e0b5: [ScalarComparison.md](https://github.com/Dugongue/MathProofs/blob/620072b0bc75bc6c8ab6ecd092332f9d22dcc7b0/TensorOrbitScalarComplexity/ScalarComparison.md) read; compares stabilizer character images and uses mode-dimension descent, not quandle orbit descent.
- 620072b0bc75bc6c8ab6ecd092332f9d22dcc7b0: [LowRankSlices.md](https://github.com/Dugongue/MathProofs/blob/620072b0bc75bc6c8ab6ecd092332f9d22dcc7b0/TensorLowRankSlices/LowRankSlices.md) read; finite-field tensor isomorphism from low-rank slice spaces, no matching attribution or quandle dependency. Changed-file patches of these three commits inspected for matching attribution. Not an audit of every new file. 

## EXT-021 — general formalization compared to antecedents

- **Subsequent general formalization and attribution scope (PASS-075, checked 2026-12-18):** [unified/README.md, lines 231–245](https://github.com/BrandonHilde/arc-chord-bench/blob/0bc9170d83c5c40e9973556385c2b0624a020d59/unified/README.md#L231-L245) explicitly places the full-turn criterion, wall-count and angle-budget arguments in the earlier computer proofs for 15–22 circles and claims the formalization, not the underlying mathematics, as its own. The root README identifies the 21/22 work as another author's candidate proofs and links the attributed reviews above. Directly inspected [Loops.lean, theorem at line 231](https://github.com/BrandonHilde/arc-chord-bench/blob/4032f0dcec80e6557ff6cc30b2e897f4448d6446/lean/CirclePacking/Loops.lean#L231): equivalence of Packable(b+1,n) with a choice of n radial distances satisfying nonpositive demand along every closed walk, derived from polar distance inequalities and existence of a potential. Git path history records its addition on 2026-12-04 13:28 UTC, after the 21-circle review (2026-12-03 22:18 UTC). [Shells.lean](https://github.com/BrandonHilde/arc-chord-bench/blob/0bc9170d83c5c40e9973556385c2b0624a020d59/lean/CirclePacking/Shells.lean#L27-L31) adds Packable.peel and Packable.wrap; the accompanying tight-loop condition is explicitly paper-only. However, [nor's October 11 exposition, radial search section](https://nor-blog.pages.dev/posts/2026-10-11-circle-in-circle-packing-15-20/) already uses the angular inequalities and Floyd–Warshall cycle exclusion. The project's table for n=23–30 uses lower radii at most n=20, not our optimality bounds for 21/22. Exact21/27/30 Lean modules prove existence of the specified packings, not global minimality. Thus a general formal extension of shared packing methods is documented, but specific dependence on our novel results or certificates is not established; retain review classification and count once. No kernel replay.

Root README, unified README and five Lean files retrieved at pinned main. Blobs: unified README 2f8182858059920e8fe91a209fca29417bb59e64; Loops 93069ad016f3543423b969ccee49cea6fcecd4d2; Shells e9768e0a8f3f84a09d980499afd2764654776168; Exact21 59701f6c20d0fec9cccaac68f549644cca644e95; Exact27 cb0893dba935d615f5bdffc80e715677f8555038; Exact30 94941f60b5b2a483f9787bb1ceb32e37e4bfb9cd. Exact21 theorem packable_21 at line 891, Exact27 at 1361, Exact30 at 1638. Shells imports Loops, Loops imports Unified; none of these imports an optimality-21/22 replay. Path-specific history of unified README contains four commits Dec 4 (13:06, 13:16, 13:28, 13:35 UTC). [Earlier review creation commit 1db671ba](https://github.com/BrandonHilde/arc-chord-bench/commit/1db671ba4a3195f6bc61f97fd306052329e66065) recorded Dec 3 22:18:30 UTC; main 0bc9170d unchanged from prior check; repo metadata reports zero forks. Explicitly distinguished timing from proof dependence.

## OEIS and Left to Solve proof-level search

Read [n1stal PR #175486](https://github.com/lefttosolve2/open-math-agents/pull/175486), created Dec 1 23:30:45 UTC, merged Dec 3 11:51:24 UTC, head 3f1736c781f3c67f03968b59db0c73bb4836fa2e. Read changed-file patches proofs/oeis-a023393.R1.H1.lean (blob 122c3e2e6298014fe4ca3bab7dd4e566f214e278, 210 lines) and reductions/oeis-a023393.R1.lean (ba334696d1b618dab0619b3246f095660d0fb5dd). H1 gives lower witnesses of 27,38,50,64,80,98,118 disks in outer integer radii 6–12 from Packomania coordinates rescaled and rounded to thousandths; exact integer pair-separation and containment tests. H2 is the distinct upper obstruction for one more disk, not proved by this patch. [Left to Solve H1 page](https://lefttosolve.com/p/oeis-a023393.R1.H1) directly confirms platform credit n1stal (dated Dec 5) and reported kernel checking. H2 page direct open failed. [c10-glitch PR #228710](https://github.com/lefttosolve2/open-math-agents/pull/228710) created Dec 8 18:00:12 UTC, head 3e1611f05009cdf88cf4fa1e16194a5ef9169687, no merged_at in metadata: actual patch modifies casts, lemma projection notation and resource options in the same H1 proof. Neither uses our 21–23 optimality proof or BrandonHilde's later exact loop test. No new qualifying use.

## GitHub reverse-link and fork screening

Code search via REST, cap 30: all seven queries below returned total_count=0, incomplete_results=false, including two retried following HTTP 429.
- "packable_iff_loops" -repo:BrandonHilde/arc-chord-bench
- "Packable.peel" -repo:BrandonHilde/arc-chord-bench
- "arc-chord-bench" -user:BrandonHilde -user:555tery
- "Undecidable stabilization in conjugation quandles" -user:Dugongue -user:555tery
- "terminal connected orbit" "hyperbolic" -user:Dugongue -user:555tery
- "5.43971895907221345548572088220456245009053985410225" -user:555tery -user:BrandonHilde
- "MathProofs" "Topology.md" "quandle" -user:Dugongue -user:555tery

Initial issue-search REST queries rejected with HTTP 422 for missing is:issue/is:pull-request. Corrected scoped queries:
- repo:lefttosolve2/open-math-agents A023393 is:pr — two PRs assessed above.
- "arc-chord-bench" -author:BrandonHilde is:issue — two results, our own issue #113 and unrelated camlib #445 (machining title).
- "arc-chord-bench" -author:BrandonHilde is:pr — four titles about CAD geometry, game graphics or geodesic polyline search, not a packing or quandle link. Excluded at title-screening stage.
- "Undecidable stabilization in conjugation quandles" -author:Dugongue is:issue — zero.
- "packable_iff_loops" is:pr — zero.

Direct forks endpoint requests for the two external projects and own quandle repository rejected by connector allowlist (HTTP 400). For external projects checked repository-level forks_count instead; no inference about copied/not-forked repos.

## Outcome

Two existing evidence records strengthened (EXT-024, EXT-021): precise source chronology for documented direct reuse and a source-level account of a general formalization, carefully distinguishing prior shared methods from specific dependence on our work. No new independent citation, research-use group or reclassification. Counts remain 74 records: 14 primary groups / 13 external identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 9 secondary, 4 related, 1 technical. No proof replay, no contact or issues posted. Limits: selected source files and histories only, transient rate limits, endpoint restrictions, inaccessible direct pages, bounded public search and no exhaustive scientific database or archive census. 

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
