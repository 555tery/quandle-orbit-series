# PASS-060 — Mathfell catalogue, Burnside publication follow-up and independent Roth formalizations

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and excerpts of PASS-059 and PASS-045, EXT-008, EXT-010, EXT-030 and EXT-013. Baseline 72 records, 14 research-use groups / 13 external identifiers. Shifted to the newly discovered Mathfell ledger, separate formalization lineages and recent changes of external group-theory projects. Repeated broad name searches for possible fresh indexing and the Pessolano check because of the newly published registration.

## Public web and catalogue discovery

Fast queries actually submitted:
- "Danil Pokulevskii" "quandle" -site:github.com -site:hexagonmath.org -site:aixiv.online (30 days)
- "555tery" "Kourovka" "20.51" -site:github.com (30 days)
- "Pokulevskii" "quandle" site:explore.openaire.eu OR site:api.semanticscholar.org OR site:zbmath.org
- "Покулевский" "квандлы" OR "группы Бёрнсайда"
- "555tery" "Darné" OR "residual nilpotence" -site:github.com

This batch returned empty search results. Direct read attempts at https://api.openalex.org/works?search=Additive%20Stabilization%20Bounds%20for%20Quandle%20Orbit%20Series%20and%20Group%20Towers and https://api.datacite.org/dois?query=creators.name%3APokulevskii both failed with tool access errors. No inference about zero citations from failed API access.

Slow queries actually submitted:
- "Orders and derived subgroups of four free metabelian Burnside groups" Pessolano
- site:mathfell.com "Pokulevskii" OR "555tery"
- site:mathfell.com "quandle" "orbit series"
- site:mathfell.com "Behrend" "555tery"
- site:mathfell.com "Collatz" "9k+5" OR "adjacent"

Search returned the Pessolano Delphi and Mathfell entries, GitHubHelp mirror of the older README, own Hexagon papers and aiXiv metadata, unrelated Lysenok Burnside literature, Cairn C-58's older cached unverified snapshot (not evidence superseding later reviews) and the [Mathfell ledger](https://mathfell.com/ledger). Direct ledger find operations for Pokulevskii and 555tery found no matching text; Behrend also had no match. Finds for quandle, Hamiltonian-connectedness and density-one descent returned adjacent mathematical topics. This ledger's rendered table does not establish absence from all its individual claim pages or underlying sources.

Directly opened [Mathfell Burnside entry](https://mathfell.com/claims/metabelian-burnside-four-exponents-2026-12-16), identifying Pessolano and the Dec 16 claim, status claimed, only original Hexagon source referenced. Followed two other ledger entries:
- [Tyler B. Hughes, decimal last-digit density-one descent](https://mathfell.com/claims/decimal-last-digit-density-one-descent-2026-12-16), Dec 16; the entry distinguishes this result and formalization of known classical Collatz density-one descent from universal convergence. Original Hexagon 2612.02698v1 could not be opened. No new attribution established; primary paper remains uninspected.
- [Romain Kocupyr, iterative re-sifting](https://mathfell.com/claims/erdos-142-k3-iterative-resifting-2026-12-16), Dec 16; followed its original reference and directly read the [Hexagon paper's abstract, provenance and seven-reference bibliography](https://hexagonmath.org/2612.02580v1). See source checks below. Not a complete inspection of the four-page PDF or all Lean modules.

## Repository history and Burnside publication follow-up

Fetched main heads:
- JoshWright22/tcs-conjectures fb339f870a1796e43d598fe7e1054dd80d32aa6a, Nov 30; unchanged from EXT-008, last commit concerns small Turan sensitivity cases.
- BhavJain07/open-problems-results 5693ff142d777ae53963964f8a8ec0409345c267, Dec 16 18:57:52 UTC; changed JANAF thermochemical tables audit, not a mathematical descendant of Kourovka work. Directly read the [current Kourovka audit, line 212](https://github.com/BhavJain07/open-problems-results/blob/5693ff142d777ae53963964f8a8ec0409345c267/results/kourovka-20.51/audit/AUDIT.md#L212), blob e8a8f026a1d816f07b4ddecde32b56743c3a4ee7, retains the previously known issue #73 reference. Already EXT-010.
- Toolbloxindex/solved-problems main metadata and changed-file listing retrieved; visible recent changes concern Palomar status and registry link synchronization. Not a complete proof-history inspection.
- PianothShaveck/MetabelianBurnsideOrders 4ff4097cde33c705886cfa3d0ef257dbb6bdb8c6, Dec 16 13:55:40 UTC. [Commit diff](https://github.com/PianothShaveck/MetabelianBurnsideOrders/commit/4ff4097cde33c705886cfa3d0ef257dbb6bdb8c6) updates README and CITATION.cff to add Hexagon 2612.02882v1 and Palomar-2026-12-16-000017. Directly read [README](https://github.com/PianothShaveck/MetabelianBurnsideOrders/blob/4ff4097cde33c705886cfa3d0ef257dbb6bdb8c6/README.md), blob d18f9ff506296aecab3fe9676f4c2a5db5aa9691, and [PROOF_CORRESPONDENCE.md](https://github.com/PianothShaveck/MetabelianBurnsideOrders/blob/4ff4097cde33c705886cfa3d0ef257dbb6bdb8c6/PROOF_CORRESPONDENCE.md), blob e8645fe4a4c41e6aa75db1b6d8d6a74d55a05ae6. Retains the four orders 2^374, 5^526, 3^888, 2^2017; the source traces proof lineage to the author's signed Dec 12 Left to Solve submission and Schreier labeling / FactorBridge.iso. No explicit reference to us in these two sources. Directly fetched issue #1 comments: empty returned timeline. Direct opens of the new Hexagon and Palomar pages failed, but [Delphi's record](https://delphi.science/r/palomar/PALOMAR-2026-12-16-000017) and Mathfell corroborate the published registration metadata. The new primary article bibliography remains uninspected. No historical priority or independence determination; the same computed order for M(2,16) is insufficient to establish reuse. Existing PASS-045 exclusion and EXT-031 review unchanged. No new record.

## Kocupyr: direct source checks

Repository searches (cap 10 or 20):
- "Romain Kocupyr" in:readme: 10 returned, various quantum and coding projects.
- user:RoaminS erdos-142: two repositories below.
- user:RoaminS roth: zero.
- "quandle-orbit-series" -user:555tery -user:0thernes: known Igor Silva fork only.

[Roth formalization README](https://github.com/RoaminS/erdos142-kelley-meka-lean4/blob/8a4235794616e99183a65fa18779128a1e5c3535/README.md), blob 29a118bf0b021bf1046f3b28577b57fe7f8e51b9, at main revision Dec 17 06:25:57 UTC, clarifies existential C versus internal 10^40. [BreakEight.lean lines 4–16](https://github.com/RoaminS/erdos142-kelley-meka-lean4/blob/8a4235794616e99183a65fa18779128a1e5c3535/Erdos142/BreakEight.lean#L4-L16), blob 92b3f888595e04a96af631037f6dde1351d62ff5, imports the local GrowthSeven module and states logBoundThreeBreakSeven, witnessed by 10^40 and Seven.explicitSeven. The Hexagon abstract and bibliography identify Kelley–Meka, Bloom–Sisask, Raghavan, Croot–Sisask, Chang and Roth. Claimed exponent 1/7 is distinct from our 2/11 project; no evidence of use of our proof in these inspected sources. The README cites YaelDillies/apap and the author's companion repository; formal audit limited to endpoint and metadata, not recursive import closure.

[Companion structural and Rankin README](https://github.com/RoaminS/erdos142-rk-bounds-lean4/blob/137031db1f96a8566ed93ab6d5e94e1d91440fa8/README.md), blob d2039a0a4e3dc2233b2471f7f2bcedd473cb6dfd, main initial release Dec 13 20:56:29 UTC, claims a two-level parity shell denominator floor(d u²/2)+1, general Rankin construction and uniform C=4 classical lower bound. [Lift.lean](https://github.com/RoaminS/erdos142-rk-bounds-lean4/blob/137031db1f96a8566ed93ab6d5e94e1d91440fa8/Erdos142/Lift.lean), blob 2f96e6257eaa5eec3bf339d1bfb330f7f71550f1, imports local Cube, defines Avoid and includes shell at line 104. No matching named attribution in either inspected file. A parity refinement to classical spheres is not evidence of reuse of our two-band torus or five-strip operator. No independent proof replay.

## Exact references and code searches

GitHub code search (cap 10):
- "IsDiscreteTorusPotential" -user:0thernes: zero returned. Follow-up to the PASS-059 transfer package, checking external reuse of its exact interface.
- "7259938522" -user:555tery: 10 returned, capped; paths concern unrelated numeric data and software prompts (including circle-packing data), not confirmed references; contents not exhaustively audited.
- "555tery/quandle-orbit-series/issues/73" -user:555tery: zero returned despite known EXT-010 reference in alternate owner/repo#73 format. Demonstrates indexing/query limitations.

No new independent citation group identified. No independent Lean replay, full-text audit of all linked articles or exhaustive citation graph search.

## Outcome

Counts unchanged: 14 research-use groups / 13 external identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. No evidence record amended: all verified positive references were already in the registry, and new adjacent results did not meet the dependence criterion. Limitations: OpenAlex and DataCite API access failures; inaccessible primary Hexagon Burnside and Hughes articles and direct Palomar entry; incomplete search indexes and capped GitHub results; selected source files only. Do not equate catalogue entries about parallel work with citation of our research.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
