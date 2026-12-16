# PASS-047 — two-sided witness enclosure and bibliographic API checks

Date: 2026-12-16. Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-046, EXT-022, EXT-035, EXT-024, EXT-004 and EXT-025. Baseline 72 records, 14 research-use groups / 13 external identifiers. Followed exact witness descendants and screened the separate subquarter transfer research chain.

## Public web

Submitted the following searches:
- "Deldor14" "Behrend" witness -site:github.com
- "555tery" "Biquandles and switch algebras" -site:github.com
- "Pokulevskii" "Pell" quandle citation -site:github.com
- "Pokulevskii" "stabilization" -site:github.com -site:hexagonmath.org -site:aixiv.online
- "555tery" "palomar" December 16 2026 (7-day window)
- "555tery" "Collatz" site:arxiv.org OR site:zenodo.org OR site:hexagonmath.org
- "Danil Pokulevskii" site:zbmath.org OR site:mathscinet.ams.org OR site:hal.science OR site:osf.io
- "0.580509634454" Behrend

Returned already indexed aiXiv:2612.05045 (Pell paper, published 14 December, indexed 15 December, zero discussion comments displayed), Hexagon listing 2612.02112v1, Optimization Problems 4c (Palomar verification still stated), and Donahue's research archive. No new confirmed independent attribution from returned results. Direct requests to OpenAlex and Crossref works APIs using ORCID 0009-0005-9873-1294 were inaccessible via the web tool; MathSciNet blocked by robots. This is a failed access attempt, not evidence of zero citations in those databases.

## Code searches

Queries and returned counts (cap 30):
- "behrend_issue6_exact" (30, capped)
- "0.58050965680760636" (6)
- "679229575" (30, capped, noisy numerical substrings)
- "2.505367084148222" (2)
- "ManinGanzHexagonPaths" "Topology" (2, no external URLs in filtered return)
- "quadirectional-topological-conduit" (30, capped, Donahue's corpus)

The first two queries surfaced the current atlas revision ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3 and a distinct two-sided audit of the fixed witness. Other results were already known sources or unrelated numeric matches; capped lists are not exhaustive.

## EXT-004 — additional fixed-witness development

Directly read [lab/two_state_audit/README.md](https://github.com/0thernes/erdos-142-atlas/blob/ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3/lab/two_state_audit/README.md), [comparison.md](https://github.com/0thernes/erdos-142-atlas/blob/ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3/lab/two_state_audit/comparison.md), [Enclosure.tex](https://github.com/0thernes/erdos-142-atlas/blob/ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3/lab/two_state_audit/Enclosure.tex), [TwoState.lean](https://github.com/0thernes/erdos-142-atlas/blob/ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3/lab/two_state_audit/TwoState.lean) and [checks.txt](https://github.com/0thernes/erdos-142-atlas/blob/ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3/lab/two_state_audit/checks.txt). Author Alexander Stephen Donahue dates study v1.0.0 to 12 December. First directly documented in this evidence entry 16 December. Retains our step 61 displacement parameters, integer witness at 091d255a and interpolation allowance 20. The abstract and README give a two-sided fixed-operator growth enclosure [0.580509634454,0.580509669844], improving the original published lower rate 0.58050963 by 4.454e-9. The separate stronger brackets and modified operators already documented in EXT-004/022 are not superseded by this historical result. The recorded rational checker reports 4,227,201 nodes, witness SHA256 e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2, extremal corrected ratios at (4,123) and (5,78), PASS finite bilinear certificate. The manuscript bibliography items I and W (lines 227–230) explicitly credit 555tery's research thread and proof package; lines 217–218 credit Deldor14 for original method and 555tery for refinement, witness, interpolation and written transfer.

Lean source inspected in full. TwoState.coefficient proves sqrt(8 log(1/lo)/log 2) < 2.505367173. TwoState.enclosure proves lo^n f <= T^[n] f <= hi^n f under operator monotonicity, admissible-class preservation, scaling, interpolation and nodal hypotheses. It does not itself establish those hypotheses for the concrete continuous operator or integer transfer. Recorded exact checks and author-reported Lean verification are not independent replay in this pass. The integer consequence remains conditional. Add a distinct documentary supplement to EXT-004, not a new author/group, current record or peer-reviewed result.

Also read [UNIFORM_PREFIX.md](https://github.com/0thernes/erdos-142-atlas/blob/ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3/docs/UNIFORM_PREFIX.md), [tower_update README](https://github.com/0thernes/erdos-142-atlas/blob/ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3/lab/tower_update/README.md) and the first 100 lines of CHANGELOG.md. The uniform prefix guide separates the known numerical audit from independent prefix theorems; no new use of our result in those prefix theorems established.

## Separate Roth / Erdős 160 chain

Read [c0ldzy17/roth-subquarter README](https://github.com/c0ldzy17/roth-subquarter) and [Donahue's subquarter consequences README](https://github.com/0thernes/erdos-142-atlas/blob/ed92a424d22df7f58fc2fcc3e06f5f3f99186ac3/lab/omni_subquarter_erdos160_ratio16/README.md). The former reports Lean verification of all fixed exponents s<1/4 via moment-based density increments; the latter explicitly identifies that R3 development as input for 11 Lean consequences, including a rainbow 4-AP lower bound of order exp(c(log N)^(1/12)) and adjacent-ratio window [3,16]. This is not evidence of dependence on our separate 2/11 exponent or our Erdős 160 proposal; EXT-025 already records Donahue's historical comparisons. No reclassification. Only README claims screened, no local kernel replay.

## Outcome

One additional source-level witness development in existing EXT-004. No new independent group, author or citation record. Counts unchanged: 14 primary groups / 13 identifiers; citations 12, reviews 16, acknowledgments 18, secondary 7, related 4, technical 1 = 72. Limitations: capped code results, unavailable OpenAlex/Crossref API requests, MathSciNet robots restriction, no independent mathematical or certificate replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
