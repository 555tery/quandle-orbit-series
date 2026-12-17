# PASS-072 — updated formal corpus and sigma-asymmetric successor source checks

Date: 2026-12-18 (local date). Type: Search.

## Preparation

Read current EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md tail, PASS-071, SEC-004, SEC-006, SEC-002 and relevant portions of EXT-004 and PASS-055. Initial main 28273f9a6edbe4428725d9a7c1f388eb0f5118aa. Baseline 74 records, 14 research-use groups / 13 external identifiers. Focus on updated formal-proof corpus and direct code-level evidence of subsequent Behrend constructions, not another broad exact-title sweep.

## Public web

Slow queries submitted:
- "555tery" "formalization" "GigaLean" OR "Lean" dataset -site:github.com
- "Danil Pokulevskii" "certificate" -site:github.com -site:hexagonmath.org (7 days)
- "github-555tery-quandle-orbit-series-114" -site:github.com
- "555tery" "Behrend" site:huggingface.co OR site:zenodo.org OR site:erdosproblems.ai
- "Pokulevskii" "quandle" site:mathworld.wolfram.com OR site:ncatlab.org (7 days)
- "Deldor14" "witness" Behrend -site:github.com (14 days)
- "Pokulevskii" "Behrend" "displacement" -site:github.com (14 days)
- "Shlok Bendkule" "Pokulevskii"
- "555tery" "Kawane" "Behrend" -site:github.com
- "555tery" "Elsholtz" "Roth" "certificate" -site:github.com

Returned already registered Optimization Problems 4c, Bounds Ledger mirror, MathWorld indexed quandle article, AI Proof Watch assessment and problem pages, aiXiv first and second abstracts, BCNW Q5.7, Correia's distinct orbit-tree problem record and own Hexagon preprints. The Pell paper's citation of our first paper is self-citation. No new independent attribution surfaced. The 4c catalogue identifies Kawane's newer sigma-asymmetric construction and its distinct Alex Gu input, investigated below. Domain-qualified search is not exhaustive direct database access. No direct PDF analysis undertaken.

## Current formal-proof corpora

Fetched main of ricfulop/mit-cba-gigalean at 8afafb9d974455c0d68bc87b6afa7cb4e5f8fc45 (17 Dec 18:21:53 UTC, commit message reports index of 5,589,754 Lean files), and mit-cba-gigalean-corpus at 2bb01ae8c9455e0f60fdd56eb4e412d43e407460 (17 Dec 18:42:50 UTC, 15 bundle sync). Directly read [our current directory entry](https://github.com/ricfulop/mit-cba-gigalean/blob/8afafb9d974455c0d68bc87b6afa7cb4e5f8fc45/directory/by-repo/555tery__palomar-formalization.md), blob f5650ea71aec24c37e090e3028d2ee5632aab8a2, unchanged from PASS-055. It retains upstream pin 8ec30758cead60a42d72e5df17a99152e5d128c9, three formal files, Lean 4.36.0, palomar_registry community provenance. [Current corpus README line 1837](https://github.com/ricfulop/mit-cba-gigalean-corpus/blob/2bb01ae8c9455e0f60fdd56eb4e412d43e407460/README.md#L1837) still lists same three files, 0.03 MiB archive and same upstream pin. Targeted guessed directory path for main quandle-orbit-series returned 404; no claim about absence from all shards. Existing SEC-004; no evidence of new training or downstream proof use. No LFS archive downloaded or replayed.

Main of arr-research/arr-research.github.io remains 17b32c8158f56c50292d57a7a2aed45ca90099b0 (Dec 5), and GasStationManager/VibeRegistry 392f55ed9f5ccab944412164e637701d7bb7967e (Dec 14), corresponding to existing SEC-006 and SEC-002. No new main change since pinned evidence; no full branch census.

## Exact code search and source examination

GitHub code queries (cap 30):
- "555tery/palomar-formalization" "require": six returned, all Donahue reports or manuscript paths.
- "555tery__palomar-formalization" -user:ricfulop: two, our own evidence files.
- "QuandleResearch.Proofs" -user:555tery: zero.
- "BehrendCertificate" -user:555tery: two, known Tao catalogue and VibeRegistry.
- "github-555tery-quandle-orbit-series-114" -user:555tery -user:arr-research: zero.

Read three actual Donahue files at 2f120e2d2397f4062cf21e336a68be47a8e47980: [docs/INTERVAL_AUDIT.md](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/2f120e2d2397f4062cf21e336a68be47a8e47980/docs/INTERVAL_AUDIT.md) (lines 28,30), [Literature.md](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/2f120e2d2397f4062cf21e336a68be47a8e47980/Literature.md) (lines 51,58,59,64,70,72,88), and [DEC14_2026_FRONTIER_UPDATE.md](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/2f120e2d2397f4062cf21e336a68be47a8e47980/DEC14_2026_FRONTIER_UPDATE.md) (line 120). These retain already indexed historical 73/250, Palomar check and displacement/witness comparisons. The literal word require in the search is not a package-import dependency. The older verification checks C96, not the later operator. No separate research-use group.

## Successor construction screening

Directly read pinned README files:
- mrsoarer-rgb/erdos-142-4c at 14c7291f88b7b7960afd2bf816d336f3e23a3b4a (Dec 14): Reid Ryo Kawane's v5 depth-four DP1 certificate, 2.5856858564, reproduces ER, LaVerdi K2 and Kawane K4 in an author-reported operator check. No matching handle/name in README.
- [l4rp7/behrend-4c-depth5-dp1](https://github.com/l4rp7/behrend-4c-depth5-dp1/tree/287aafb1e7a691e6d94192653c90214a30747bab), Dec 13. Shlok Bendkule claims K5 rate 560302979/10^9, C4c <= 2.5856851036; explicitly extends Kawane K4. Directory contains three verifier/control Python files, certificate, hashes and README; no matching named attribution in README. Not a complete audit of Python or inherited mathematics.
- 0thernes/erdos-142-behrend-4c-world-record at bd1c7751c3d537b6ce3bc846ca22a8060000bacf (Dec 16 08:29:38 UTC) README reports rate 0.580518344 and C4c < 2.505332615 improving Gu; no named dependence on our refinement. No current record assertion.

Repository queries (cap 20): user:mrsoarer-rgb behrend in:name (one, c4c-behrend-lean4); user:0thernes sigma in:name (zero); user:l4rp7 behrend in:name (one, previously mentioned depth-five repository).

New source-level screening of [Kawane's sigma-asymmetric formalization](https://github.com/mrsoarer-rgb/c4c-behrend-lean4/tree/b205721b1224c1c592e01e8d04f5eea48f7c50e5), pinned main Dec 15 22:23:05 UTC. Directly read README, lean/PalomarChallenge.lean (blob 507512e3353636e068ae0e749b236ae083ba1d8c), [lean/PalomarSolution.lean](https://github.com/mrsoarer-rgb/c4c-behrend-lean4/blob/b205721b1224c1c592e01e8d04f5eea48f7c50e5/lean/PalomarSolution.lean) (blob 68d2d7f4d0291a5c360027db103d8b15570ca255), and lean/lake-manifest.json (empty packages array). Solution contains tower_grid_slice_gives_integer_no_three_ap at line 2888, tower_nonempty_all_dimensions at 3007, behrend_constant_exact_rational_log_bracket at 3012. README reports base-(2M) encoding of a single height-potential slice, combinatorial carry exclusion and rational bracket C4c < 2.505332492 at rate 4644147/8000000. It explicitly places the measure/eigenfunction bound outside Lean in Zenodo 10.5281/zenodo.25235911. No matching surname, handle or Deldor14 text found in fetched Lean files. Gu2026 appears as comparator in Challenge; the catalogue credits Gu as construction input. Empty manifest establishes no external Lean package in this package, not independence of mathematical ideas. Did not inspect companion Zenodo archive, full paper bibliography or replay Lean. No evidence of specific dependence on our work, no new citation, no claim of proof correctness or world record. Retain as screened lead only.

## Outcome

No new confirmed independent citation, mathematical reuse, or reclassification. 74 records, 14 research-use groups / 13 identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 9 secondary, 4 related, 1 technical. Index and report only. Limitations: scoped code search, one directory 404, incomplete web/database coverage, selected sources instead of full proof history, companion Zenodo archive uninspected, no independent Lean or numerical replay. No Undermind used.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
