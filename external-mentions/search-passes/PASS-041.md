# PASS-041 — spectral geometry, algebraic descendants and m-sequence provenance

Date: 2026-12-16. Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-040 and evidence EXT-011, EXT-015, EXT-024. Selected spectral geometry and related algebraic research outside the heavily searched Behrend corpus; investigated the unconfirmed m-sequence lead.

## Public web searches

Queries actually submitted:
- "555tery" "Lauret" OR "Linowitz" OR "cyclotomic"
- "Pokulevskii" "isospectral" OR "lens spaces"
- "cubic trace rigidity" "quandle" OR "Lauret"
- "0x8423" "Pääkkönen" -site:github.com
- "Pokulevskii" "biquandles" -site:github.com -site:hexagonmath.org
- "Pokulevskii" "normal closure" quandle -site:github.com
- "555tery" "Dugongue" -site:github.com
- "555tery" "Kourovka" -site:github.com
- "hexagon:2612.02511v1" -site:hexagonmath.org
- "Biquandles and switch algebras" "Pokulevskii"
- "0009-0005-9873-1294" -site:hexagonmath.org -site:github.com
- "555tery" site:osf.io OR site:figshare.com OR site:hal.science OR site:mathnet.ru
- "Pokulevskii" site:zbmath.org OR site:mathscinet.ams.org OR site:crossref.org
- "Покулевский" "квандл" OR "биквандл" -site:github.com
- "Pokulevskii" "Pell" -site:hexagonmath.org -site:aixiv.online

Returned the already indexed [Hexagon additive-stabilization preprint](https://hexagonmath.org/2612.01373v1) and [aiXiv reproduction of its metadata](https://aixiv.online/abs/2612.04320), unrelated spectral/quandle papers, and false ORCID matches in unrelated DBLP records. No new external attribution established. A direct OpenAlex author lookup (https://api.openalex.org/authors/https://orcid.org/0009-0005-9873-1294) failed in the web tool; MathSciNet blocked by robots. Domain-filtered searches do not establish full database coverage.

## Source-level search

GitHub code queries (returned counts): "lauret-linowitz-highest-volume" (5), "cubic relative-trace" (4), "7462647316" (32, noisy numeric matches), "ManinGanzHexagonPaths" (1), "Undecidable stabilization" (3), "lower normal closure tower" (8), "koolkao" "Conjecture 5.7" (3). External mathematical hits in the stabilization queries are the known Dugongue material.

Repository queries: "Lauret" "Linowitz" in:readme (6); "contranormal" in:readme pushed:>=2026-12-01 (0); "skew braces" in:name,description pushed:>=2026-12-01 (1); "quandle" "stabilization" in:readme -user:555tery (12); "binary m-sequence" in:readme pushed:>=2026-12-01 (9).

### Spectral geometry and algebra

- [Dave Goel, Lauret–Linowitz spectral uniqueness](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces): read README, tex/main.tex, [introduction](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/blob/main/tex/sections/sec1_intro.tex) and [discussion and bibliography](https://github.com/david44hello/paper_lauret-linowitz-lens-spaces/blob/main/tex/sections/sec7_discussion_refs.tex). The README dates v2.01 to December 6 and links Zenodo 24912656 and Hexagon 2612.00642. No explicit attribution to Pokulevskii, 555tery, koolkao or the quandle repository in those inspected files. The work concerns spectral uniqueness and small totient orders rather than an established dependence on our subgroup-order-three proof. Not a citation; no full mathematical comparison or proof audit.
- [sntntHb, Lauret–Linowitz Q8.9](https://github.com/sntntHb/lauret-linowitz-q8-9-quotient-commensurability-lean4): README concerns quotient commensurability of length-isospectral spherical space forms, not Q4.10. No credit to us in README.
- [Miyamoto-Renya/tetrahedral-skew-braces](https://github.com/Miyamoto-Renya/tetrahedral-skew-braces): Korean README and [01-braces-and-4d-topology.md](https://github.com/Miyamoto-Renya/tetrahedral-skew-braces/blob/main/docs/01-braces-and-4d-topology.md) read; no explicit matching name, handle, repository or identified dependence on our results.
- [DanielZagaynov/lean-open-problems](https://github.com/DanielZagaynov/lean-open-problems) and [Mazery123/hurwitz-homology](https://github.com/Mazery123/hurwitz-homology): README reads show related formalization and rack/homology work, no matching attribution.
- [koolkao NOTE.md](https://github.com/koolkao/lauret-linowitz-highest-volume/blob/main/NOTE.md) still states Conjecture 5.7 at line 405 (blob a903611394b9ae1fa7fc26723a4680ce33af7d9c); no explicit credit to our proof in the fetched note. EXT-011 already documents the external review, not downstream use.
- [Dugongue Topology.md at f3d70fc](https://github.com/Dugongue/MathProofs/blob/f3d70fc6668a54f175bf7fe3a02a7b54ea9e3a7f/ManinGanzHexagonPaths/Topology.md#L9) names our Proposition 3.2 and Theorem 4.2, and explicitly uses the constructions. Its blob b35daa8aa4b0873add927eba6cdf576627b52ef3 is identical to the previously cited revision fb4fcc3b in EXT-024. The [newer README](https://github.com/Dugongue/MathProofs/blob/f3d70fc6668a54f175bf7fe3a02a7b54ea9e3a7f/ManinGanzHexagonPaths/README.md#L24) indexes this research direction. No new mathematical dependence or author established.

### m-sequence provenance follow-up

Fetched the first page (up to 100 comments) of Left to Solve PR #155507 directly via GitHub API. The exact-mask/number search within the returned comments found the already documented [alchemist2014 review](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7318927792), timestamp 2026-12-01T17:12:26Z; the original separate degree-15 posting was not identified. Global issue queries author:alexanderlvdi "Pääkkönen" (0), author:alexanderlvdi "m-sequence" (0), "0x8423" (10, unrelated hardware/software uses), "6360139/32767" (0). No new link between the author of the coincident witness in PASS-040 and our contribution. The witness remains a lead, not a citation or allegation. No request for attribution was sent.

## Outcome

No confirmed new record, reclassification or proof replay. Counts remain 14 primary research-use groups / 13 external identifiers, 12 citations, 16 external reviews, 18 acknowledgments, 7 secondary, 4 related and 1 technical = 72. Search incomplete; mutable main-branch sources noted above are not immutable publication snapshots. No evidence of absence beyond inspected files and search coverage.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
