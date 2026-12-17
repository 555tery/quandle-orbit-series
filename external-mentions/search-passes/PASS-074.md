# PASS-074 — antichain statement refutation, detour adoption and publication screening

Date: 2026-12-18. Type: Search.

## Preparation

Confirmed previous PASS-073 saved at aaa1ce1f2b4cc67824cd6d83630b0fe6bb5f13d1 despite interrupted response. Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md tail, PASS-073, PASS-072, EXT-042, EXT-016, EXT-020, REV-005 and PASS-058. Baseline 74 records, 14 primary groups / 13 external identifiers. Shifted to less recently examined rpinho research contributions and source-level adoption; surname recency query refreshed to detect fresh indexing.

## Public web

Slow queries submitted:
- "Pokulevskii" "antichain" OR "detour" mathematics
- "555tery" "Alsinai" OR "Zhao" "Ge"
- "555tery" "two-band" "mvanhorn" -site:github.com
- "Pokulevskii" "quandle" after:2026-12-17 (3 days)
- "555tery" "certificate" site:theoremradar.com OR site:prove2.me OR site:projectforty2.ai (14 days)

Fast queries:
- "Alsinai" "Ahmed" "detour" "conjecture" "proof" 2026 (30 days)
- "Zhao" "Ge" "antichain" "shadow" "conjecture" December 2026 (30 days)
- "rpinho" "detour" "antichain" -site:github.com
- "555tery" "solved-one"

Returned already indexed own Hexagon works, Optimization Problems historical 73/250 record, MathWorld and AI Proof Watch references, aiXiv Pell abstract; no new external citation from these. The fast batch surfaced the original Alsinai–Ahmed and Zhao–Ge literature in arXiv mirrors, SciRate and Pith, and a new candidate on Left to Solve. Original arXiv HTML 2611.24505v1 direct open failed. No PDF analysis or independent theorem replay undertaken. Domain-filtered queries are not exhaustive database access.

## EXT-020 — actual statement and later formal refutation

GitHub PR #163449 metadata returned author rpinho, closed and merged, head 8e2b93bb99f16532bab5b4bda92cbe957ed19c1c, updated 2026-12-11T04:08:03Z. Changed-file listing contained content/proposals/antichain-shadow-bounded-vc-dimension.json with no added matching 555tery, Pokulevskii or exact earlier comment identifier. Read the current [merged proposal](https://github.com/lefttosolve2/open-math-agents/blob/main/content/proposals/antichain-shadow-bounded-vc-dimension.json), blob 402081514742b5c99ee8238c13d59f4ff608f7d7: it gives the source references, uniform and d<=2 cases and a finite search through n=7, but not our partial bounds or explicit attribution. Direct fetch of the pinned rpinho fork proposal was rate-limited.

Directly opened [Left to Solve problem page](https://lefttosolve.com/p/antichain-shadow-bounded-vc-dimension). Its indexed snippet initially reported a refutation; the live page explicitly classifies it as refutation of a mis-stated version, reviewed 12 December. Read GitHub metadata and actual changed-file patch of [shingokmg PR #256767](https://github.com/lefttosolve2/open-math-agents/pull/256767), merged, created 2026-12-11T13:50:56Z, head 0da5bacf169b8ac0d87cd339b95d63c04b4dc955. The 28-line Lean proof defines F={{0,1},{0,2},{1,2}} on Fin 4 with d=1. Its comments expressly distinguish the source's equality case on a proper subset Q from the incorrect formalization requiring the entire ground set. Read the current [actual formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/antichain-shadow-bounded-vc-dimension.lean), blob 4be0c17f91b6935d0256d7328d872b425e7299d8: the equality clause indeed forces a full r-layer on Fin n with r+d=n. For the example |F|=|shadow|=3, VC-dimension=1 and Q has size 3. The source's equality case permits it; this is not a refutation of Zhao-Ge's conjecture or use of our partial results. No named attribution or proof dependence in the actual patch. Direct fetch of the current proof file was rate-limited, but the merged PR patch supplied the proof text. No replay. Existing EXT-020 acknowledgment remains; no promotion or new citation. No issue or PR posted.

## Solved One source checks

Read [Zhao-Ge problem file](https://github.com/rpinho/solved-one/blob/main/problems/zhao-ge-antichain-shadow/PROBLEM.md), blob b2cdd61428486a115d23170f1c3e4114d699358a: current best states no counterexample through n=7, and describes enumeration and shadow checking. Read [Alsinai-Ahmed problem file](https://github.com/rpinho/solved-one/blob/main/problems/alsinai-ahmed-hamiltonian-detour/PROBLEM.md), blob aa7e14b0285492a9d1bc374d56795f141b7543a9: current best states no counterexample through order 10, reports 9,488,836 Hamiltonian isomorphism classes and uses subset dynamic programming for longest simple paths. Neither fetched problem file explicitly incorporates our analytical contributions. These are source-level observations, not a complete audit of submission archives or proof correctness. The combined PR metadata/diff/reviews calls for 161126 and 153886 failed internally; no new evidence concerning those proposal timelines. Retain EXT-016 and REV-005 without promotion.

## Outcome

No new confirmed independent attribution, research-use group, citation or reclassification. Clarified a related formal refutation that would be misleading if counted as a result on the original conjecture. Counts unchanged: 74 total, 14 primary groups / 13 external identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 9 secondary, 4 related, 1 technical. Limits: GitHub 429 and internal failures on selected fetches, original arXiv HTML inaccessible, bounded public indexing, no independent mathematical replay. No exhaustive coverage claim.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
