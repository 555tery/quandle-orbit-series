# PASS-046 — inherited two-state witnesses, remainder estimates and Collatz fingerprints

Date: 2026-12-16. Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-045, EXT-026, EXT-023 and SEC-007. Baseline 72 records, 14 primary groups / 13 external identifiers. Focused on later work deriving further estimates from already attributed constructions, rather than counting repeated name matches.

## Public web

Eight queries submitted:
- "555tery" "Collatz" "defect" -site:github.com (14 days)
- "Pokulevskii" "Behrend" "transfer" -site:github.com (14 days)
- "555tery" "Riesz product" -site:github.com
- "Pokulevskii" "quandle" site:researchgate.net OR site:academia.edu OR site:mathnet.ru
- "quandle-orbit-series" site:gitlab.com OR site:codeberg.org OR site:archive.org
- "555tery" site:leansearch.net OR site:reservoir.lean-lang.org OR site:plausible.lean-lang.org
- "ai-discovery-data" "Behrend" Cunningham
- "2.50536707434" OR "2.50536707964" -site:github.com

Known Hexagon additive stabilization, Delphi historical two-band result, Barritz paper and Cunningham's public optimization-constants page appeared; no newly confirmed external author or attribution in returned results. Codeberg blocked by robots. Domain-filter queries do not constitute direct exhaustive searches of all those services.

## GitHub code discovery

Queries and returned counts (cap 30):
- "frontier_tower_transfer" (7)
- "cycle4_geometry" (12)
- "srikant07-dev/erdos-142-progression-free-sets" (4)
- "14596" "Collatz" (30, capped and noisy)
- "John-Colvin" "defect" (2, own)
- "7776" "11664" "Collatz" (30, capped and noisy)

The first three yielded later supplements within the known srikant07-dev project, known Donahue material, and unrelated cycle names. The Collatz integer pairs yielded largely unrelated numerical occurrences.

## EXT-023: documented continuation of the inherited witness

Directly read full [cycle5_terminal.md](https://github.com/srikant07-dev/erdos-142-progression-free-sets/blob/fd8646d0daa2bb3eaebae37962378fd58ee59442/supplement/cycle5_terminal.md), [cycle5_retrim.md](https://github.com/srikant07-dev/erdos-142-progression-free-sets/blob/fd8646d0daa2bb3eaebae37962378fd58ee59442/supplement/cycle5_retrim.md), [cycle5_deep_audit.md](https://github.com/srikant07-dev/erdos-142-progression-free-sets/blob/fd8646d0daa2bb3eaebae37962378fd58ee59442/audits/cycle5_deep_audit.md), [cycle4_geometry.md](https://github.com/srikant07-dev/erdos-142-progression-free-sets/blob/fd8646d0daa2bb3eaebae37962378fd58ee59442/supplement/cycle4_geometry.md), [cycle5_retrim.py](https://github.com/srikant07-dev/erdos-142-progression-free-sets/blob/fd8646d0daa2bb3eaebae37962378fd58ee59442/checks/cycle5_retrim.py), [historical replay transcript](https://github.com/srikant07-dev/erdos-142-progression-free-sets/blob/fd8646d0daa2bb3eaebae37962378fd58ee59442/evidence/previous/cycle5_replay.txt), and CITATION.cff. The supplements are dated 13 December by the author; first inspected for this registry on 16 December. CITATION.cff attributes authorship to the project rather than giving a personal name; retain the established project identifier.

Cycle 4 explicitly credits Deldor14 for geometry, Danil Pokulevskii (555tery) for parameters and witness, Donahue et al. for table. Its modified displacement and correction produce the claimed rate lambda=0.58050965928. Cycle 5 terminal expressly relies on the same witness, normalization, and pointwise correction bound. It uses a state-dependent terminal interval w(s)=min(1/2,1/3+0.731s), common initial state (3/10,0), and block-volume factor >0.845 lambda^d to decrease the secondary coefficient from 13.57 to 6.302, while keeping the leading natural-log coefficient sqrt(-8 ln lambda) approximately 2.085854910383. The retrim supplement keeps W and displacement, enlarges epsilon from 10^-13 to 4.9*10^-13, reports a positive lower residual >1.5*10^-14 in 2048 cells and block factor >0.8451 lambda^d. Its claimed estimate is ln(N/r3(N)) <= sqrt(-8 ln lambda)*sqrt(ln N)+6.135*(ln N)^(1/4)+O(ln ln N). This reduces the secondary coefficient about 54.79 percent relative to 13.57 without changing leading rate.

The exact checker asserts residual positivity, cell count, block factor, weighted inequalities and a rational fourth-power comparison giving coefficient <6.135. Deep audit section 4 reports exact internal checks of the enlarged trim; its table identifies external review as pending and cautions against combining a weaker leading rate from another draft with the stronger secondary coefficient. Historical replay transcript records PASS for earlier geometry/checks but is not an independently executed replay of retrim here. No proof replay, peer-review or global record claim. This is explicit transitive mathematical dependence within the existing EXT-023 group. Append the new detail to that record; do not increase group counts.

## Other source checks

- [bruscaj/open-collatz FrontierIdentities.lean](https://github.com/bruscaj/open-collatz/blob/ce745da445e0d4adc62039e0aa9477c1e8cae749/lean/frontier/Collatz/SevenStepCertificate/FrontierIdentities.lean), blob bd25af1cfe2a9b69b32af44914a9a6f6984792ba: fetched and searched for our surname, handle, John-Colvin, 14596 and specific affine pairs 7776z+107 /11664z+161. No matches in fetched file. Not a full project audit.
- [eliottcassidy2000/math, Collatz bank reset](https://github.com/eliottcassidy2000/math/blob/4a9b9ce6252490b9aea2369e4dc850cbf20e4918/05-knowledge/results/collatz_bank_reset_20261019.md), blob cfebde68da74bfc0992a4447c3ac463fbf063415: numeric hit 14596 appears as substring of a long integer, no established attribution or relevant defect identity.
- [Cunningham public analysis](https://tecunningham.github.io/ai-discovery-data/math-optimization-constants.html) still describes one AI-credited step for constant 4c. Directly confirmed main of tecunningham/ai-discovery-data at c2235e44ed6375b461b601e33776360a4677edaf, same revision as SEC-007. CSV row 749 and AI-credit review row 96 still identify 555tery2026. The web-rendered aggregate reports 456 steps in 2026 and 105 AI-credited, while pinned repository README says 452 and 104; this is a snapshot discrepancy of aggregate numbers, not evidence of another contribution or a new dataset record. Keep existing pinned SEC-007 counts and classification. No analysis rerun.

## Outcome

One substantive extension of existing EXT-023 documented. No new independent research group, citation record or reclassification. Counts unchanged: 14 research-use groups / 13 external identifiers; 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limitations: Codeberg blocked, capped numerical searches, incomplete source coverage, aggregate snapshot discrepancy, no independent mathematical replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
