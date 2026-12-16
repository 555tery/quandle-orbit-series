# PASS-054 — recent descendant commits, precise algebraic fingerprints and adoption checks

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and relevant excerpts from PASS-053, PASS-046, PASS-037 and PASS-020. Read EXT-005, EXT-009, EXT-011, EXT-012, EXT-016, EXT-020, EXT-024 and EXT-033. Baseline 72 records, 14 research-use groups / 13 external identifiers. Prioritized change detection in known users' repositories and exact fingerprints of less searched algebraic results, followed by checks of acknowledged contributions in primary source files. Repeated the date-limited issue and aiXiv status checks only to look for changes.

## Public web and scholarly platforms

Fast queries actually submitted:
- "Pokulevskii" "quandle" "cited" December 2026 (7 days)
- "Pokulevskii" "Biquandles and switch algebras" -site:hexagonmath.org
- "Pokulevskii" OR "Pokulevskij" OR "Pokulevsky" "quandle" site:zbmath.org OR site:mathnet.ru OR site:hal.science
- "Покулевский" "квандл" OR "квандлы" OR "биквандлы" -site:github.com
- "555tery" "Kourovka" "8.8" -site:github.com
- "555tery" "quandle" site:huggingface.co OR site:leanprover-community.github.io OR site:leansearch.net
- "555tery" "Collatz" site:ccchallenge.org OR site:rstation.ai OR site:collatz-lab.org
- "555tery" "Behrend" "December 16" OR "December 17" -site:github.com (7 days)
- "0009-0005-9873-1294" -site:github.com
- "Pokulevskii" "quandle" site:openalex.org OR site:semanticscholar.org OR site:scholar.google.com
- "Danil Pokulevskii" site:zenodo.org OR site:figshare.com OR site:osf.io
- "Pokulevskii" "Engel" "subnormal" -site:hexagonmath.org -site:github.com
- "Pokulevskii" "rack" "tropical" Donahue
- site:aixiv.online/problems "Bonatto" "5.25" "Pell"
- site:aixiv.online "Biquandles and switch algebras" "Pokulevskii"
- site:erdosproblems.com "555tery" OR "Pokulevskii"
- site:mathoverflow.net "555tery" OR "Pokulevskii"
- site:ccchallenge.org "Pokulevskii" OR "555tery"

Slow queries:
- "555tery" "Kourovka" "8.8"
- "Pokulevskii" "quandle" -site:hexagonmath.org -site:github.com -site:aixiv.online
- "555tery" "Behrend" -site:github.com -site:teorth.github.io -site:hexagonmath.org -site:delphi.science
- "555tery" "Collatz" -site:github.com -site:gitwal.com -site:teapawt.org

Returned own Hexagon papers and already indexed aiXiv entries, plus unrelated bibliographic results (MathNet Korablev 2021, Mahidol 2024 quandle coloring quivers, unrelated DBLP records, and original quandle literature). The arXiv 2405.12329v3 listing (Lages and Lopes, Super Hayashi Quandles, revised 10 December) concerns cycle profiles of connected quandles; its abstract is not evidence of reuse of our later preprints. No full-text audit of that paper. Domain-filtered search does not establish comprehensive direct database coverage.

Directly opened [aiXiv:2612.05045](https://aixiv.online/abs/2612.05045) and [aiXiv:2612.04320](https://aixiv.online/abs/2612.04320): both display zero discussion comments and no newly identified reproduction report. Followed the author search link to [aiXiv search](https://aixiv.online/search?q=Danil+Pokulevskii), where the two known papers appeared first, followed by unrelated semantic search results. The [Q5.25 problem page](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-5-25) again appeared in the search index with two results from our Pell paper and status claimed disproved, no independent check. Direct opening of that problem page still failed. Already SEC-003 / PASS-053, not a new finding. The [public forum](https://aixiv.online/forum) was opened; no matching discussion in the displayed thread listing. Direct opening of [Erdős 142](https://www.erdosproblems.com/142), [Erdős 160](https://www.erdosproblems.com/160), [OEIS A002067](https://oeis.org/A002067) and [OEIS A081556](https://oeis.org/A081556) failed; Erdős Problems robots restrictions also returned. No claim about absence of new entries or comments on these inaccessible pages.

## Change detection in known users' repositories

Fetched main heads of:
- srikant07-dev/erdos-142-progression-free-sets: fd8646d0daa2bb3eaebae37962378fd58ee59442, unchanged from PASS-046.
- 0thernes/erdos-142-atlas: 961b89fe1122cb024f45c682d0fd2b4b58e5863a, unchanged from PASS-051.
- John-Colvin/By-The-Numbers: 8c349e616843f74b870e47aae99f85515c0e5155, release 40 joint Syracuse ranks; already screened in PASS-050.
- 1337isnot1337/collatz: ff8d53c5a32c3da1884fd35c897c95b396bd34a0, sponsors heading only. Recent main history (ten commits) returned Dec 10–11 work on width 617120970 and sponsor documentation; no later main mathematical changes in that response.
- CubeJerry/open-math-agents: 1049d40ee270105b49b223786721a9828f229151, commit message mo-286821 (#91588); no branch census or proof audit.
- Bush-turkey-labs/erdos142-lean-certificate: f544f26b30fc8478bd6f936a73ca6a9344491a72, the already recorded 38/125 certificate.
- Dugongue/MathProofs: initial main fetch 2fdd6ca4893b8bc15e68789e440a80225842a3da; subsequent recent-history search returned 7b1ca5659b1ecccd716befd59ca5df4b33cb5ba6 as newest commit. These are separate observations, not proof of a fixed snapshot across the whole pass.

Recent commit listings (empty query, descending committer date, cap 10) fetched for Dugongue, Davis and Colvin.

### Dugongue (EXT-024)

Inspected the changed-source diffs of three recent commits:
- [2fdd6ca](https://github.com/Dugongue/MathProofs/commit/2fdd6ca4893b8bc15e68789e440a80225842a3da), 16 December 20:43:05 UTC: AbsoluteRayOrbits/Absolute.md, README.md, Single.md, Towers.md and associated files. The stated input is Howe, Huffman, Kohlmeyer and Kruer, [Division Points and Arithmetic Frobenius for Signed Ray Class Fields](https://hexagonmath.org/2612.02201v1), specifically Fourier formulas and normal-basis assertions. Simultaneous approximations of embeddings, Laurent powers and trace-coherent systems are not shown to depend on our normal-closure towers.
- [32b1d6a](https://github.com/Dugongue/MathProofs/commit/32b1d6ab5de9aabd447e27b4f07e37d4e6b2fc38), 20:41:15 UTC: MagnusObstructions/Magnus.md, a higher Massey-product obstruction algorithm for balanced relators, using unitriangular assignments and leading Magnus terms. No matching named citation or repository link in the retrieved diff; similarity of unitriangular constructions alone is insufficient.
- [7b1ca56](https://github.com/Dugongue/MathProofs/commit/7b1ca5659b1ecccd716befd59ca5df4b33cb5ba6), 20:43:47 UTC: InvariantChargeSpectra/Averaging.lean; finite-additive diffuse charge and signed inequalities, not evidence of quandle-orbit reuse.

These checks concern the retrieved changes, not all intervening commits or the entire corpus. Existing EXT-024 remains valid for the specific Topology.md argument, not blanket attribution of the author's other work.

### Colvin (EXT-026)

Read changed-source diffs of [release 37](https://github.com/John-Colvin/By-The-Numbers/commit/16c1a9640e02884c174f577f4f1d9bad6e4ed6ea), 16 December 16:26:18 UTC, Results/37-Disk87.lean, and [release 36](https://github.com/John-Colvin/By-The-Numbers/commit/05895bd47cda238018ffe9016848e809b0edc747), 16:15:22 UTC, Results/36-IntermediateMean.lean. The former verifies finite point triple determinant bounds for Heilbronn triangles, not circle-in-circle optimality; the latter develops regular-neighborhood avoidance and product–quotient expectation estimates in generalized dihedral groups. No matching attribution or explicit imported result from our project in returned diffs. No proof replay. No new EXT-026 dependency.

## Exact code fingerprints and recent discussion

GitHub code search (cap 25):
- "Pokulevskii2026" -user:555tery: 4, all previously indexed Donahue quadirectional-topological-conduit files.
- "TropicalDominance" -user:0thernes -user:555tery: 0.
- "COL-068a" -user:555tery -user:1337isnot1337: 1, huyvquoc/boxdev list_eurotransplant.txt; unrelated candidate based on filename, not inspected in full.
- "cubic trace rigidity" -user:555tery: 0.
- "Intersection of descending inner twisted commutator classes" -user:555tery: 0.
- "1+(s-1)(d-1)" "Engel": 3, own Pell paper materials.

Recent issue queries (cap 25, updated >= 2026-12-17, -author:555tery -user:555tery), for each of "555tery", "Pokulevskii", "quandle-orbit-series": no returned hits. This repeats the date window from PASS-053 to test for newly indexed replies. No exhaustive search of comments or unindexed branches asserted.

## Acknowledgment-to-adoption checks

Directly fetched full source texts at current main; screened for exact handles, names, original comment IDs and relevant terminology.
- [rpinho, Alsinai–Ahmed PROBLEM.md](https://github.com/rpinho/solved-one/blob/main/problems/alsinai-ahmed-hamiltonian-detour/PROBLEM.md), blob aa7e14b0285492a9d1bc374d56795f141b7543a9: still problem/benchmark description, no named adoption of our candidate proof. Existing proposal credit EXT-016 unaffected.
- [rpinho, Zhao–Ge PROBLEM.md](https://github.com/rpinho/solved-one/blob/main/problems/zhao-ge-antichain-shadow/PROBLEM.md), blob b2cdd61428486a115d23170f1c3e4114d699358a: still finite counterexample search through ground-set size 7, no matching adoption of our partial bounds. EXT-020 unchanged.
- [koolkao, variance NOTE.md](https://github.com/koolkao/mo478393-counterexample/blob/main/NOTE.md), blob 446f96a7707150c35bab9f51f60d3b20fdd5c309, v1.0.0 dated Nov 28: no matching named attribution or equiangular argument. Existing EXT-012 actual proposal credit remains; this check does not imply absence from every other file.
- [koolkao, Lauret–Linowitz NOTE.md](https://github.com/koolkao/lauret-linowitz-highest-volume/blob/main/NOTE.md), blob a903611394b9ae1fa7fc26723a4680ce33af7d9c, v0.3.1 dated Nov 28: Conjecture 5.7 still appears at line 405 and no matching 555tery/Pokulevskii attribution in the returned text. Existing external review EXT-011 is not a new downstream result. No reclassification.

## Outcome

No new confirmed citation, research-use group, or reclassification. Corrected the compact SEC-003 navigation description to include the already recorded Q5.25 linkage from PASS-053; no new evidence entry or duplicate. Counts unchanged: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limitations: inaccessible OEIS and Erdős problem pages, direct Q5.25 opening failure, incomplete scholarly database and GitHub indexing, selected recent diffs rather than complete history, no independent Lean or numerical replay. No exhaustive coverage or mathematical correctness claim.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
