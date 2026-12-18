# PASS-077 — Recent Collatz and ProofAtlas descendant provenance

Date: 2026-12-18 (local). Baseline main c9e62b3898a8ee1a2519e7fcdfc72be9f8c6239a. Read root index, maintenance protocol, search index and PASS-075/076. Focus on newly changed external projects and specific reverse links.

## Source checks

- Cinna Davis repository main bcbc1e61749a9fcfbde21bddf3c583d8da6fa791, 18 December 06:31:55 UTC, merged PR 4 from seatrunk. Read [full research note](https://github.com/1337isnot1337/collatz/blob/bcbc1e61749a9fcfbde21bddf3c583d8da6fa791/research/lau-density-gpu-selectors.md), blob e76b3e95338ea0ad02fae456ffc10d41848b46a5, README and changed-file patch screening (note, JSON, C verifier). Reported exact rational Tier 1C density inputs improve 10.002523 to 12.650006 at q=36 and 13.601923 at q=41. Explicit provenance is Kenny Lau's AxiomMath/CollatzPositiveDensity, prior adaptive CDF cascade and section 188/193 work. No demonstrated dependence on our adjacent-pair reduction or COL-146a. These are histogram inputs, not an end-to-end density proof. No replay.
- Dugongue/MathProofs main 8542fe82fba313f7576c09bca5296e243c215086, 18 December 06:55:29 UTC. Read [new package README](https://github.com/Dugongue/MathProofs/blob/8542fe82fba313f7576c09bca5296e243c215086/UniversalEngineOnFourProofAtlasProblems/README.md), blob 2faa5efdf95108cd60d371c9a72319167f46b72a, root README and screened 22 changed-file patches. Four partial results on evasiveness, log-rank, Fourier entropy-influence and sample compression explicitly build on Universal Engine packages and separate classical literature. No matching quandle attribution or demonstrated dependency on EXT-024. Not a full proof audit.
- srikant07-dev/erdos-142-progression-free-sets main fd8646d0daa2bb3eaebae37962378fd58ee59442 (Dec 14) and ZachL111/erdos-142 main 1d7940109b04259f76b624295722de8be02a2913 (Dec 17) unchanged; root READMEs read, no new attribution identified.

## Discovery

Web fast queries: `"Pokulevskii" "quandle" "extension" -site:github.com -site:hexagonmath.org -site:aixiv.online`; `"555tery" "thin-shell" -site:github.com`; `"555tery" "COL-146a" -site:github.com`; `"Erdos142BlockCertificate" -site:github.com`. Returned known MathWorld and AI Proof Watch indexed material, including the group-actions category page (https://aiproofwatch.com/problems/subtopic-group-actions), same contribution and source as SEC-008, not a new group. No new attributable source in returned results. Search-index text only, not direct verification of those pages.

GitHub REST code search: `"COL-146a" -user:555tery`; `"lau-density-gpu-selectors" -user:1337isnot1337`; `"UniversalEngineOnFourProofAtlasProblems" -user:Dugongue`. All returned total_count=0. Indexing limitations apply.

## Outcome

No new confirmed groups or reclassification. 75 records, 14 primary research-use groups / 13 external identifiers, 13 citations/comparisons, 16 reviews, 18 acknowledgments, 9 secondary, 4 related, 1 technical. Selected source and patch checks only; no independent proof replay, exhaustive archive or scholarly database census. No new evidence files warranted.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
