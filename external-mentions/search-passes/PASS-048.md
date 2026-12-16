# PASS-048 — second-order signed towers and independent reducible-set upper bounds

Date: 2026-12-16. Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md (including the category and evidence index), MAINTENANCE.md, SEARCH_LOG.md, PASS-047, PASS-046, PASS-036, EXT-004, EXT-047, EXT-006, EXT-002, EXT-042 and EXT-043. PASS-047 was already saved in main. Baseline: 72 evidence records, 14 primary research-use groups / 13 external identifiers. This pass investigates citation chains beyond the direct users of our C-58 and two-state witnesses, focusing on recent independent research rather than duplicating the previous fixed-witness audit.

## Public-web search

Queries submitted:
- "Pokulevskii" "quandle" citation OR bibliography -site:github.com -site:aixiv.online -site:hexagonmath.org (30 days)
- "Zachary J. Lewis" "signed displacements" Behrend citation (14 days)
- "555tery" "Lean" site:gitlab.com OR site:bitbucket.org OR site:zenodo.org (30 days)
- "555tery" "Erdős" site:openproofnetwork.org OR site:qedmarket.com OR site:qunxing.ai (30 days)
- "Pokulevskii" "prime plateau" van der Waerden (30 days)
- "Pokulevskii" "orbit series" site:hal.science OR site:mathnet.ru OR site:arxiv.org OR site:osf.io
- "Upper bounds for non-midpoint reducible sets" "Eren"
- "Mangesh Raut" "Convex envelopes" progression
- "signed-displacement torus tower" "ZachL111" Donahue

The first group returned unrelated literature and no confirmed new attribution in the displayed results. The second group returned Donahue's archive README, with the K=16 tower listed as R135 / 0TH-2026-045 and the separate December 15 end-to-end signed-tower claim. Those archive entries are external authors' reported claims, not independent kernel replay here. Direct opening of https://doi.org/10.5281/zenodo.25118661 was inaccessible. Domain-filtered queries are not a direct exhaustive search of all named platforms.

## GitHub discovery

Code queries (cap 35): "SignedLowerBound" "roth" (2, no external URLs in returned list); "30409/100000" (31, mostly numerical collisions); "38/125" "Behrend" (10, known Donahue sources and unrelated sports data); "Erdos142BlockCertificate" (1, own); "PlanarReducibility.exists_reducible_torus_region_exact_area" (1, own). No new inherited certificate found by these exact-name searches.

Repository queries (cap 35): erdos-142 in:name pushed:>=2026-12-10 (35); "signed displacements" in:readme (35); "Behrend" "reducible" in:readme pushed:>=2026-12-10 (35). All reached cap; selected mathematically relevant new candidate repositories for direct inspection, not an exhaustive list.

## Second-order signed-tower chain: EXT-047

At [Donahue's multitier repository revision e3e0c6b](https://github.com/0thernes/erdos-142-behrend-4c-multitier/tree/e3e0c6b04082400456f443967f1d30f7a664070c), main committer timestamp 2026-12-15T18:21:20Z, read README, THIRD_PARTY_NOTICES.md and the [complete manuscript](https://github.com/0thernes/erdos-142-behrend-4c-multitier/blob/e3e0c6b04082400456f443967f1d30f7a664070c/paper/MultiTier4c_WorldRecord_Erdos142.tex), blob cd1eedd13490ab3f809171f041240e3f240f935b. Lines 92, 328, 370–371 explicitly cite ZachL111 and his signed-displacement tower. The author reports a K=16 construction at grid 16000 with lambda >= 0.58051756, natural-log coefficient <2.08582882, base-two coefficient <2.50533574, compared with Lewis's K=1 lambda >=0.580517 and C2 <2.5053379476. The README reports 272,033 rational subintervals and six-kernel certificate formalization. No independent replay of these checks or verification of geometric transfer. The source has no matching 555tery/Pokulevskii/Deldor14 name or identifier in its fetched manuscript or third-party notices. This establishes a second-order bibliographic/methodological link to Lewis (EXT-047), but Lewis explicitly excludes our numerical bounds from his own proof. Therefore there is no demonstrated transitive mathematical dependence on our particular refinement. Append the chain to EXT-047 as context only; no promotion, new author group, or current-record assertion. Initial attempted paper/main.tex path returned 404; resolved actual path via directory listing.

## Independent reducible-set upper bounds

[Faruk Eren Çıracıoğlu, Upper bounds for non-midpoint reducible sets in small abelian groups](https://github.com/erenciracioglu-dotcom/reducible-sets-bounds/tree/16b854e7ffaa2f112026f875e1341b7098f422ff). CITATION.cff records full name, release date 12 December and DOI 10.5281/zenodo.25118661. Directly read README and [note/note.tex](https://github.com/erenciracioglu-dotcom/reducible-sets-bounds/blob/16b854e7ffaa2f112026f875e1341b7098f422ff/note/note.tex), blob 78e0931a8d2c8662f2dcc75f45a7bc27c6a68ab2. Reports exact finite maximum M((Z/7)^2)=19, M((Z/9)^2)=30 and 77 <= M((Z/15)^2) <= 81, deriving v2 <= 81/225=0.36 and v3 <=25/81. Author credits Elsholtz–Roth Proposition 7.5(b) for discrete-to-torus upper transfer; bibliography has four entries (Elsholtz–Roth, Bloom, two proof-checker projects), no direct matching attribution to our work. This is a related upper-bound program, not an extension of our lower certificate on the evidence inspected. Author reports independent AI-assisted computation, not replayed here. DOI inaccessible; no separate source claim. Retain as screened lead only.

## Other primary sources

- [Mangesh Raut, December 13 working papers](https://github.com/mangeshraut712/erdos142/tree/e4c70edcaca15c366f64391585104a09445f6503/output/erdos142_dec13): read README, list of 21 papers, REVIEW_21.md, full TeX envelopes.tex (blob 7fdae9d882ff8c44242348d80ee3299a4aff5b4c), triple_lift.tex (46015b09a639b29f61fe14b74bbeb696903f9ff3), reciprocal.tex (85df01a1077665ab32330b224b2e13824d488dcf). The first two blobs were rechecked at the pinned main revision. No matching name, handle, CubeJerry, Lewis, Deldor14 or Donahue identifiers in fetched manuscripts. No inference about the other 18 papers. These are related torus and progression-free constructions, not established reuse.
- [max-otc/crx-erdos-142](https://github.com/max-otc/crx-erdos-142): README credits OpenAI's quasipolynomial Szemerédi bound as analytic input for Lean formal-conjectures lower variant; no identified dependency on our work.
- [Donahue PUBLIC_MAP.md](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/main/docs/PUBLIC_MAP.md), fetched blob 27d2a863ae145fe14c29ab57dbd4c06614cb0512, G10 describes Bush Turkey Labs' density 38/125 using CubeJerry interfaces; G25 retains our external-mentions attribution. Already covered by EXT-004/042/043; no new independent source.
- [u00dxk2/bounds-ledger](https://github.com/u00dxk2/bounds-ledger): README and constants.json, already registered SEC-001, explicitly describe catalogue mirroring. No new independent mathematical-use classification.
- [alexanderlvdi/verified-results](https://github.com/alexanderlvdi/verified-results): refreshed README, no matching attribution in fetched text; no new provenance evidence for the earlier PASS-040 lead.

## Outcome

No new confirmed external attribution or direct research-use group. One second-order citation chain documented in EXT-047 without promotion. Counts unchanged: 14 primary groups / 13 identifiers; 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limitations: capped searches, inaccessible Zenodo DOI, incomplete paper and database coverage, no independent mathematical or computational replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
