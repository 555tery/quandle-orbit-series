# PASS-052 — non-Behrend certificate fingerprints and independent Roth developments

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and PASS-051, PASS-049 and PASS-043 (relevant excerpts returned), EXT-014, EXT-015, EXT-018, EXT-019, EXT-021, EXT-025, REV-004 and SEC-004. Baseline 72 records, 14 primary research-use groups / 13 external identifiers. Shifted to exact certificate fingerprints for finite discrepancy, circle packing and quantum capacity, author adoption checks, and competing new Roth exponent proofs. A refresh of recent issues was justified by possible new replies.

## Public web and bibliographic APIs

Queries actually submitted:
- "Pokulevskii" "quandle" "biquandle" "Pell" December 2026 (7-day window)
- "555tery" "Kauffman" "quandle" -site:github.com
- "555tery" "Pääkkönen" discrepancy -site:github.com
- "555tery" "Lauret" "Linowitz" -site:github.com
- "555tery" "Erdős 128" "certificate" -site:github.com
- "555tery" "Palomar" "Roth" -site:github.com (7-day window)
- "555tery" "quandle" site:gitlab.com OR site:codeberg.org OR site:archive.org
- "progression-free-sets-lean" "Çıracıoğlu" github
- "2683148454825" discrepancy
- "15300546" "Ponce" quantum
- "arc-chord-bench" "packing" -site:github.com
- "555tery" "palomar-formalization" -site:github.com -site:teorth.github.io
- "Brandon Hilde" "21" "packing" "proof"
- "Jamar Johnson" "degree discrepancy" binary
- "Faruk Eren Çıracıoğlu" "2/11" Roth "Pokulevskii"
- "555tery" "arc-chord-bench"

The [Optimization Problems 4c catalogue](https://teorth.github.io/optimizationproblems/constants/4c.html) retains the already indexed historical 73/250 result and Palomar verification. It identifies the new Cir2026 v2.0 work (15 Dec, DOI 10.5281/zenodo.25229180), investigated separately below. Codeberg was blocked by robots. Direct [OpenAlex title query](https://api.openalex.org/works?search=Additive%20Stabilization%20Bounds%20for%20Quandle%20Orbit%20Series%20and%20Group%20Towers&per-page=3) and [Crossref bibliographic query](https://api.crossref.org/works?query.bibliographic=Additive%20Stabilization%20Bounds%20for%20Quandle%20Orbit%20Series%20and%20Group%20Towers&rows=3) were inaccessible; do not interpret this as zero citations. [Brandon Hilde's hosted project](https://www.brandonhilde.com/arc-chord-bench/) also inaccessible; GitHub source used instead. Other returned web results were largely irrelevant or already known. No new public-web attribution confirmed.

## Exact fingerprints and source adoption

GitHub code searches (cap 25): "2683148454825" (2, own), full degree-28 archive SHA-256 37955f09e48d5f3d50c9a1654e8fb97ba5163cd9fec6b94410613e3eafc7078e (2, own), "arc-chord-bench" -user:BrandonHilde (2, own), circle-21 archive SHA-256 30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290 (1, own), "15300546/4194304" (2, own), "7288146050" (408 timeout), "7275292419" (25, capped, unrelated numeric matches in data files). Result counts are returned counts, not full corpus counts; the absence of known external records in these search results demonstrates indexing limitations.

### Discrepancy: EXT-015
- **Project-level attribution, PASS-052, checked 2026-12-17 (local date):** [Pinned project README, revision 82662146](https://github.com/alchemist2014/msequence-exhaustive-windows/blob/82662146fea4f71e32917b6c732f99fa6620db51/README.md), section "Degree 28 follow-up, December 1, 2026", explicitly credits @555tery for the complete tie set and exact degree-28 maximum. It reports independently sweeping all 268435455 starts for each of the two lengths, with extrema of 2M D equal to 272070771836 and 5638367681486 at both lengths, and separately confirms the global certificate replay. It distinguishes the candidate asymptotic result from the finite verification and leaves full review open. Author identified as Jamar Johnson in the README. This is supplementary top-level documentary evidence for the same verification and reuse group, not a new calculation or independent citation. [Pääkkönen's repository README](https://github.com/fv2fm2z7rk-droid/An-Empirical-Square-Root-Law-for-the-Degree-Discrepancy-of-Binary-m-Sequences/blob/main/README.md), blob 2b5b0bfec996c496ec7559e3b70ef6fcd0b95c0c, still describes Monte Carlo at degrees >=15 and contains no matching attribution. No independent replay or claim of adoption in a revised preprint.


### Packing: EXT-021
- **Project-level documentation, PASS-052, checked 2026-12-17 (local date):** [Pinned arc-chord-bench root README](https://github.com/BrandonHilde/arc-chord-bench/blob/0bc9170d83c5c40e9973556385c2b0624a020d59/README.md), section "The same method on a packing problem", describes candidate proofs for n=21 and n=22 posted 3 December and links its own respective rechecks. It describes the original author generically, rather than naming 555tery; attribution is explicit in the detailed subdirectory reports already indexed above. The root README says no proof for n>=23, and an attempted optimality-23/README.md fetch returned 404. This describes the external project's documented scope, not the global state of the problem or a verdict on our n=23 candidate. No new use, reviewer or independent replay.


### Quantum capacity: REV-004

Re-fetched [Ponce Martínez's manuscript at b3b8f04](https://github.com/manolosake/open-math-agents/blob/b3b8f04bf2aeac34ac87760a6ad604892558de10/capacidad-termica-critica/flujos-y-senal-optica.tex), confirming current branch resolves to the same pinned revision, blob 367ca182b480e0c03ccbc5efc466b0184c4fc72f. Abstract retains 15300551/4194304 and section 2 retains the conversion factor 999999/1000000, rather than our proposed 15300546/4194304 and 999999999/1000000000. Earlier author-side exact reproduction remains documented; no manuscript adoption or further derived theorem established. The quadratic LOCC bound remains open. No promotion.

## New independent Roth exponent and tower candidate

Repository search "progression-free-sets-lean in:name" returned one repository, [erenciracioglu-dotcom/progression-free-sets-lean](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean/tree/801c64992b1151700671f42918f958cc5c7af67b), pinned README blob 5a00823a5fb94efab30c5795e91f626f63990133. Faruk Eren Çıracıoğlu reports four upper bounds (exponents 2/11, 1/5, 1/4, 1/4 with different logarithmic factors), and a Rankin-gap theorem for k>=17. Directly inspected [AEproof.md](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean/blob/main/upper-bound/AEproof.md) (blob c501a2f16f8b2796cccdb41d1f8de3813765e921) and [AIproof.md](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean/blob/main/upper-bound/AIproof.md) (blob 3a9fdff389cee929c10f06c3e75337ad64aaa25a). The first repeats sampling at different accuracies with adaptive source restrictions and derives r_3(n)<=n exp(-c(log n/log log n)^(2/11)); the second uses successively accurate smoothings and claims the exponent 1/4. The proofs identify earlier internal AD, AC, AH steps, and the README credits Kelley–Meka, Bloom–Sisask and Raghavan, not 555tery. The linked upper-bound/LITERATURE.md fetch returned 404. The common exponent 2/11 with our Palomar draft is not evidence of mathematical dependence or priority.

Read [constructions README](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean/blob/main/constructions/README.md) (blob b0f8e0ee8787f56f0d315df734276afaec6ed732) and [three-term STproof.md](https://github.com/erenciracioglu-dotcom/progression-free-sets-lean/blob/main/constructions/three-term/STproof.md) (blob 492df73ba0a79f8378129649a5f6ab17acf20f2c). Explicitly credits Elsholtz–Roth and LaVerdi's apex-notch region, uses a grid n=240000, m=60000, changed auxiliary widths, and reports base-2 coefficient 2.584613564716 for k=3 and 2.557459141477 for k=4. Each final construction reportedly uses native_decide for a large finite check, with two other numeric implementations. No matching direct attribution to our source, Deldor14, CubeJerry or C-58 found in these documents. No replay or correctness verdict. Treat as a screened independent lead, not a new record in our citation register.

## Other source discovery and exclusions

Repository search '"Pääkkönen" "discrepancy" in:readme' returned 4 repositories: the original author's and Johnson's projects, plus two adversarial-example bibliography repositories. The latter were not inspected and do not establish attribution from their search matches.

Repository search '"circle packing" "optimality" "21" in:readme pushed:>=2026-12-03' returned 15 (cap). Read four promising root README files:
- [TheBenMeadows/packing-records](https://github.com/TheBenMeadows/packing-records/blob/main/README.md), blob fb5a23e4b53cb19154e6537a46215ba86d2e547d: coordinate improvements in multiple record tables, primarily higher-dimensional packing and coding; no matching direct attribution.
- [Hashirama1337s/moki-julio-circle-packing](https://github.com/Hashirama1337s/moki-julio-circle-packing/blob/main/README.md), blob d7ecd5558600f420bd93d45a0ebf4c7d15d0d578: distinct exact triangle n=16 result and earlier feasibility records; no matching direct attribution.
- [l4rp7/formal-conjectures-proofs](https://github.com/l4rp7/formal-conjectures-proofs/blob/main/README.md), blob 8000c32f37d7e9100afbd9b5c6a8f5cb92ffa5d2: various Packomania feasible packings, not evidence of use of our circle-in-circle optimality certificates.
- [rathmango/erdos-103](https://github.com/rathmango/erdos-103/blob/main/README.md), blob 1d34f29e8f1e3a7555581e46448cbcc51ba6cf1b: separate unit-separated diameter-minimization problem, credits Lubachevsky–Graham for a curved-hex family; no matching direct attribution.
These are README-level screens, not exhaustive source or history audits.

Recent issue queries '"555tery" -user:555tery updated:>=2026-12-16', '"quandle-orbit-series" -user:555tery updated:>=2026-12-16', '"Pokulevskii" -user:555tery updated:>=2026-12-16' returned known Davis work coordination, optimization catalogue maintenance and own Burnside outreach; the author exclusion filters repository owner, not necessarily issue author. Direct comments fetch for [PianothShaveck/MetabelianBurnsideOrders#1](https://github.com/PianothShaveck/MetabelianBurnsideOrders/issues/1) returned no comments. No new external reply established.

## Outcome

Supplementary pinned project-level documentation for EXT-015 and EXT-021, negative adoption check for REV-004, and new competing upper-bound source screening. No new confirmed independent citation or downstream-use group, no reclassification. Counts: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limitations: inaccessible OpenAlex and Crossref endpoints, Codeberg robots denial, hosted packing page unavailable, one GitHub timeout, capped and incomplete indexing, 404 on two specific source paths, no independent numerical or Lean replay. No claim of exhaustive coverage.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
