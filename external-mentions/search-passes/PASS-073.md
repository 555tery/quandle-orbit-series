# PASS-073 — recovered six-width formal endpoint and updated graph-theory manuscripts

Date: 2026-12-18. Type: Search.

## Preparation

Read current EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md tail, PASS-072, PASS-071, SEC-004, EXT-042, EXT-043, EXT-045, EXT-007, EXT-036 and relevant PASS-051 excerpt. PASS-072 already saved at ce0c8ebd9106bdb56a9066a9430a5c63c4c72270; do not duplicate. Baseline 74 records, 14 primary groups / 13 external identifiers. Focus on geometry certificate chains and graph-theory manuscript adoption, including resolving a documented missing source path.

## Public web

Slow queries submitted:
- "Gillibert" "Pokulevskii" OR "555tery" fair traversal
- "CubeJerry" "C-58" -site:github.com
- "Bush Turkey Labs" "Erdős" "certificate" -site:github.com
- "Pokulevskii" "quandle" after:2026-12-17 (3 days)
- "555tery" "folded" "Hamiltonian" -site:github.com
- "Pokulevskii" "graph" site:zenodo.org OR site:aixiv.online OR site:hexagonmath.org

Fast queries submitted:
- "CubeJerry" "signed" "six-width" Behrend
- "Jerry Jiaheng Chen" "Behrend" torus
- "Bush-turkey-labs" "erdos142" Lean
- "lnv-louis" "Gillibert" "Cayley" -site:github.com
- "Pokulevskij" "quandle" OR "rack" -site:github.com
- "Pokulevskii" site:theoremradar.com OR site:proofatlas.ai OR site:mathfell.com

Returned own Hexagon metadata/Pell self-citation, known MathWorld and AI Proof Watch indexed quandle references, known aiXiv Pell listing, and [Big O Speedrun integer multiplication](https://bigospeedrun.com/integer-multiplication) which credits CubeJerry for a distinct November multiplication research program, not the six-width Behrend construction. The shared author identifier is insufficient evidence of dependence. No new qualifying external attribution in returned results. No PDF inspected directly. Domain-filtered results are not exhaustive database queries.

## Current source history

Current-main REST checks:
- CubeJerry/open-math-agents 1049d40ee270105b49b223786721a9828f229151 (Nov 30 08:54:34 UTC).
- Bush-turkey-labs/erdos142-lean-certificate f544f26b30fc8478bd6f936a73ca6a9344491a72 (Nov 28 13:36:42 UTC), same pin as EXT-043.
- grow-qb/open-math-agents ff016ddfc3ae2843c1b63b5b9dd93b99fc32920c (Nov 28 18:59:33 UTC). Main checks do not establish complete branch histories or ordering of the earlier research branches.
- lnv-louis/math 6eec4ac56c919c3ac1f2b38f03f332f953388a79 (Dec 17 09:22:12 UTC), commit message credits Devin in both Cayley papers.

Recursive tree at lnv-louis main returned truncated=false. Directly read [Gillibert paper](https://github.com/lnv-louis/math/blob/6eec4ac56c919c3ac1f2b38f03f332f953388a79/programs/gillibert/paper/pgroups.tex) blob fb75c873587cd3828ec26fa3eef85dc3a823716e: lines 80–83 retain the order-p^3 earlier public claim and no priority claim for the specified family; bibliography lines 1033–1035 directly cites our issue #98. Author Le Nguyen Vu is named in the text's AI attribution. Same EXT-007 citation, not new. [Central V4 manuscript](https://github.com/lnv-louis/math/blob/6eec4ac56c919c3ac1f2b38f03f332f953388a79/programs/cayley-v4/paper/v4central.tex) blob 868265677cc0486b975a60021e26fb2f4e1e7d44 has no matching handle, surname or folded-lift wording in fetched source; lines 556–557 credit Devin and Claude. [NOVELTY.md](https://github.com/lnv-louis/math/blob/6eec4ac56c919c3ac1f2b38f03f332f953388a79/programs/cayley-v4/NOVELTY.md) blob 6d4bba0e07c8738c39eaf5503fe8116e267ed1a4 retains the technique-overlap references at lines 39,46,66,77. No promotion of EXT-036, no new mathematical dependence shown. No proof replay.

## EXT-042 — resolved source-path uncertainty

Recursive tree at CubeJerry revision 261416a27267fc187cc891e548b7648077947b2c returned truncated=false and identified the actual missing path, research/erdos142-20261128/round2/formal/CombinedLowerBound.lean. Directly fetched six modules: CombinedLowerBound, SixWidthsRoth, RothBridge, BlockCertificate, AsymptoticCertificate, GridDensity. The previously reported 404 was a missing formal/ path component, not absent theorem.

- **Previously unresolved round-2 endpoint located and inspected (PASS-073, 2026-12-18):** a recursive tree lookup at the already registered revision 261416a27267fc187cc891e548b7648077947b2c identified the missing formal/ subdirectory. [CombinedLowerBound.lean](https://github.com/CubeJerry/open-math-agents/blob/261416a27267fc187cc891e548b7648077947b2c/research/erdos142-20261128/round2/formal/CombinedLowerBound.lean), blob 6b0e321393a14bf6793bbcd9137e24b9b277266a, directly states and proves r_three_eventual_of_constant for every C > 2 sqrt(ln(10/3)), with conclusion using Set.IsAPOfLengthFree.maxCard 3 N. It invokes [SixWidthsRoth.lean](https://github.com/CubeJerry/open-math-agents/blob/261416a27267fc187cc891e548b7648077947b2c/research/erdos142-20261128/round2/formal/SixWidthsRoth.lean#L13-L22), blob 68345a3099965f9ea9a5a0cc22e0f3483b5f95f4, whose proof calls roth_eventual_of_constant with density 3/10, H=6000000000003 and p0=60000000000. [AsymptoticCertificate.lean](https://github.com/CubeJerry/open-math-agents/blob/261416a27267fc187cc891e548b7648077947b2c/research/erdos142-20261128/round2/formal/AsymptoticCertificate.lean#L289) explicitly credits the adaptation of our pinned Geometry.lean and imports BlockCertificate; [BlockCertificate.lean](https://github.com/CubeJerry/open-math-agents/blob/261416a27267fc187cc891e548b7648077947b2c/research/erdos142-20261128/round2/formal/BlockCertificate.lean#L1-L5) imports ClaimGeometryPinned and credits our shell/slope/interval transfer. [RothBridge.lean](https://github.com/CubeJerry/open-math-agents/blob/261416a27267fc187cc891e548b7648077947b2c/research/erdos142-20261128/round2/formal/RothBridge.lean#L67) supplies the final extremal-function bridge. CombinedLowerBound also gives the epsilon formulation and a strict improvement over the EHPS threshold 2 sqrt(ln(24/7)). GridDensity.lean was read and imports AsymptoticCertificate. This resolves the earlier 404/path uncertainty by direct source inspection, corroborating the already registered C-58-derived theorem rather than establishing a new result or group. No independent Lean replay or exhaustive recursive dependency audit.

Additional observed blobs: RothBridge 1f08bf69eeed988548d5196391fba2874edea9be; BlockCertificate 19254e6be3614077e917727ebd7903b76465c5fe; AsymptoticCertificate 0fdf4d5c766d5492c03c5a4a6807dbb2a2835da9; GridDensity 63e4270b35ecb37a4ac55a96be72641d16eaabeb. The later density 30409/100000 was already directly inspected and registered; the recovered 3/10 endpoint is historical. No claim of a stronger bound or current record.

## Outcome

One existing primary evidence record strengthened with a previously inaccessible endpoint and direct theorem calls; known graph-theory citations reconfirmed at a newer pinned revision. No newly confirmed independent citation, use group or reclassification. Counts remain 74 total, 14 research-use groups / 13 identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 9 secondary, 4 related, 1 technical. Limits: public-web indexing, selected main and historical revisions, no full branch census, no independent Lean or numerical replay. No Undermind used.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
