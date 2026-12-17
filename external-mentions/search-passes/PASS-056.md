# PASS-056 — numerical fingerprint exclusions, Collatz provenance and packing baselines

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md (initial classification and primary section excerpt), MAINTENANCE.md, SEARCH_LOG.md and excerpts of PASS-055, PASS-052 and PASS-045. Read EXT-009, EXT-021, EXT-031, EXT-032 and EXT-018. Baseline 72 records, 14 primary research-use groups / 13 identifiers. Focus: new numerical fingerprints in less studied Collatz and packing work, and algebraic certificate matches. Checked our COLLATZ_RESULTS_INDEX.md and then the original issue #116 comments rather than treating every reported external claim in our logs as our own theorem.

## Public web and literature

Submitted fast queries:
- "Pokulevskii" "Collatz" "parity" -site:github.com (30 days)
- "555tery" "Collatz" "predecessors" -site:github.com (30 days)
- "Pokulevskii" "Burnside" OR "skew braces" -site:github.com (30 days)
- "5.439718959072213455" circle packing
- "Pokulevskii" "orbit series" site:mathoverflow.net OR site:arxiv.org OR site:zenodo.org
- "Pokulevskii" "quandle" "cita" OR "引用" OR "Zitation" -site:github.com
- "3.818841679" Collatz
- "4.818841679" Collatz Inselmann
- "Collatz after the last input bit" Mangano
- "Pokulevskii" "quandle" site:mathnet.ru OR site:zbmath.org OR site:hal.science
- "555tery" "PeerSwap" OR "metabelian" site:lefttosolve.com OR site:mathoverflow.net
- site:stateofproof.org "Pokulevskii"
- site:aiproofwatch.com "Pokulevskii"
- site:rstation.ai "555tery" OR "Pokulevskii" Collatz
- site:aixiv.science "Pokulevskii"

First batch returned our own Hexagon 2612.01373v1 and a subject listing containing other authors' work; no external attribution. Second batch surfaced unrelated decimal matches (fractal dimensions and a laundry-filtration exercise), Collatz research pages and unrelated search results. The four final domain queries returned no results. Domain queries are incomplete, not direct exhaustive database searches. No new public-web attribution verified.

Directly read [Inselmann's arXiv abstract](https://arxiv.org/abs/2402.03276), first submitted 5 February 2024, v3 13 August 2024: typical shortcut approximation up to the maximal clock 2/log(4/3) times natural logarithm of input, and lower average total stopping-time bound. This is equivalent to 4.818841679... on a base-two input log scale. Our own [13 December log](https://github.com/555tery/quandle-orbit-series/issues/116#issuecomment-7673561642) explicitly credits Inselmann and deduces the uniform growing dyadic-cylinder statement from a prior power-saving estimate, not a novelty claim for the constant itself.

Directly opened [rStation paper 339](https://rstation.ai/problems/collatz/papers/339), sections 1–3 and appendix as retrieved. It claims smaller-source exclusion for a prescribed family of binary prefixes, with relative density greater than 1/3 and unrestricted incoming clocks, extending through certain continuations. The paper explicitly invokes earlier rStation papers 178 and 229 and adapts positive-map reciprocal estimates. Searches within the page for Pokulevskii and 555tery found no matching text. Followed its reference to [Nikzad, Frinkle and Bagherzadeh, On Bounds for Reciprocal Sums and Residues in Collatz Orbits, and Their Consequences](https://hexagonmath.org/pdf/2611.00033), inspected first page (text and visual) dated 22 September, revised 26 October 2026; this is the named earlier reciprocal-sum source, not our work. Did not audit all 127 pages or reproduce either proof. No demonstrated dependence on EXT-009 or our Collatz reductions.

## GitHub code fingerprint search

Queries (cap 15), returned counts:
- "4.818841679": 15 (capped).
- "3.818841679": 15 (capped).
- "5.439718959072213455": 6.
- "b7a2d4815ecad1ce65607cf11c91caff91222b41eeb3991a4520f89c67a48adc": 1 (our EXT-021, n=22 certificate archive SHA-256).
- "4481" "225" "Burnside": 15 (capped; mostly geographic data referencing Burnside, not the metabelian order computation).
- "left-nilpotent" "96" "brace": 7 (own files and a cached 2024 Trappeniers paper).
- "7276429139" -user:555tery: 15 (capped, numerical collisions in unrelated files, not confirmed links to the PeerSwap comment).

Counts are tool-returned results, not full index totals; not all unrelated candidate files were read.

### Collatz: exact clock constants, actual source scope

- [Salvatore R. Mangano and Codex, Collatz after the last input bit](https://github.com/smangano/numlogic/blob/b7231cba9e8ea593841d02d15cb3e781e242e887/paper/collatz-after-the-last-bit.tex#L850-L883), pinned source blob 509eb0ee1d3a9f6673efdbc9d0153984205729b0, revision dated 17 December 04:34:53 UTC. Corollary 1 defines C*=1+(L-1)/d=3.818841679... with L=log2(3), d=1-L/2. For fixed positive relative free-width parameter and C>C*, claims exponentially small exceptional fraction for first descent by ceil(Ck), uniformly in a prescribed low word; for all-ones word and C<C*, claims exponentially small exceptional fraction for survival through floor(Ck). Lines 875–883 explicitly exclude passage to zero free-width parameter. Inspected full source text for names and relevant references, and proof excerpt lines 822–883. Cites Terras, Everett, Bernstein–Lagarias and Inselmann among others. No named attribution to us. Our [13 December research log](https://github.com/555tery/quandle-orbit-series/issues/116#issuecomment-7678945617) treats a reported limsup lower bound at the same constant as an external claim with unavailable original proof, not an assertion of original ownership. Matching constant and different quantification do not establish reuse. No proof replay or novelty verdict.
- [vkuncak/collatz, guide chapter 6, D18](https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/guide/parts/06_density.md#L594-L613), blob c14c18af0b67838ea080e3e1917236ad26453959, pinned revision 16 December 19:06:13 UTC. Reports first passage to slowly growing f(k) with log f(k)=o(log k); jump time constant 0.634710694..., shortcut time constant 4.818841679..., logarithmic density, natural-density transfer using Mazur. Explicitly points to Tao Proposition 1.11, Inselmann's approximation and internal coupling. D19 concerns polynomial targets on thin progressions, not the same statement as a total hitting time to 1. Source lines 565–630 inspected; no matching handle or surname in fetched chapter. No demonstrated mathematical use of our work. The adjacent [D17 fixed-target predecessor estimate](https://github.com/vkuncak/collatz/blob/8afd63d1668ac1fd422f501eb7fdd22a9b5274d1/guide/parts/06_density.md#L586-L592) attributes inputs to Krasikov–Lagarias and Mazur; not evidence of use of the separately reported exponent 0.900015258789 in our log.
- [macindoe/collatz verification findings](https://github.com/macindoe/collatz/blob/f960c14697809d99c2fe1714f42b23302f2081f3/briefs/v3r6-verify-findings.md#L349-L351), blob 0c330268871cec4d2ae650e8d1180680d3ef24e8, revision dated 3 December 12:06:43 UTC. Explicitly computes 4/beta=(1-log2(sqrt(3)))^-1 with beta=2(2-log2(3)). Predates the December 13 log. This is a common drift constant, not an identifying fingerprint on its own.

The exact decimal queries did not recover our current result index for those constants, but direct #116 timeline inspection did recover the two logs above and [13 December exponent audit](https://github.com/555tery/quandle-orbit-series/issues/116#issuecomment-7679221361), which explicitly calls the exponent 9/10+1/65536 and 1/5800 coefficient a reported bound with unavailable certificate, not an independently reproduced result. Do not assign original authorship by the presence of a reported statement in our issue. No change to Collatz results classification in this external-mentions pass.

### Packing: numerical baseline versus proof reuse

- [rly/simple-mua-detection ratio.txt, line 22](https://github.com/rly/simple-mua-detection/blob/43a2fb7b43e0c0399979014c492caf33ef697ebd/util/circle_packing/ratio.txt#L22), blob 6c8980605045d8bf51dbbccb2edfd7440b78aff7, revision dated 8 April 2020, lists n=22 radius ratio 5.4397189590722134554857208822. The same table lists n=21 and n=23 values.
- [qjz66/NP-Hard InstanceConverter.cs, line 1450](https://github.com/qjz66/NP-Hard/blob/5eefc556cd1ca28ba59df8e1cafaff1460f2decb/AutoBenchmark/InstanceConverter.cs#L1450), blob a452900d552007a445c26143f7196d4c99e5405b, revision dated 28 September 2025, gives the same decimal table in benchmark code. Both pinned revisions predate the December 2026 candidate proofs, so those numerical matches cannot demonstrate use of our proof. The other two matching external file paths (rly/gratings-task-analysis and ssfc/npbenchmark) were not separately fetched; no inference about their full history. Exact n=22 proof archive hash search found only our index. Existing EXT-021 external replay remains intact. No new mathematical dependency.

## Outcome

No new confirmed citation or research-use group; no reclassification. Counts unchanged: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. This pass records rejected numerical-fingerprint candidates, not a new independent citation. Limits: bounded code search, incomplete public indexing, no recursive proof audit, no Lean or numerical replay. Full historical source review not performed for every false positive. No claim of global proof correctness or absence of all new references.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
