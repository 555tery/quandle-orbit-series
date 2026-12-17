# PASS-070 — MathWorld access recheck, published Erdős 160 abstract and Delphi downstream registries

Date: 2026-12-18 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md (classification and counts), MAINTENANCE.md, SEARCH_LOG.md tail, PASS-069, SEC-009, EXT-025 and PASS-053. Confirmed PASS-069 saved. Baseline 74 records, 14 research-use groups / 13 author/project identifiers. Rechecked the previously indexed MathWorld citation's primary-source accessibility, refreshed recent public mentions, and followed Delphi's downstream-project list as a new discovery route. No Undermind used.

## Web search and source-access checks

Fast queries:
- "Pokulevskii" "Quandle" "MathWorld" (7 days)
- site:mathworld.wolfram.com/Quandle.html
- "Pokulevskii" "quandle" -site:hexagonmath.org -site:aixiv.online -site:aiproofwatch.com -site:mathworld.wolfram.com (3 days)
- "555tery" mathematics -site:github.com -site:github.io (3 days)

Slow queries:
- "555tery" "Sharp Quadruple-Sphere"
- "555tery" "Erdos" "0.5917"
- "555tery" "Lean" "Shi" "Dong" -site:github.com
- "555tery" "certificate" -site:github.com -site:github.io -site:aixiv.online -site:hexagonmath.org (7 days)
- "Pokulevskii" "Behrend" -site:github.com -site:github.io (7 days)
- "555tery" "Collatz" site:rstation.ai OR site:airr.science (7 days)
- site:aixiv.online/abs "555tery" -site:aixiv.online/abs/2612.05928
- site:hexagonmath.org "555tery" -site:hexagonmath.org/2612.01373v1 -site:hexagonmath.org/2612.02112v1 -site:hexagonmath.org/2612.02511v1
- "555tery" "certificate" site:zenodo.org OR site:softwareheritage.org OR site:palomar-registry.org

Returned MathWorld indexed page, our own Hexagon first paper and profile, known Delphi catalogue and Sirui Lu impact page, Cairn C-58, self-authored @EKapov reply in the Davis social thread, unrelated Eriksson company and QuantConnect Lean pages, and the newly observed aiXiv abstract described below. No new independent author or direct research-use group established. Search exclusion operators did not consistently exclude known domains.

### SEC-009: MathWorld

Search result again returned full section Further Details and four reference entries, including the exact Hexagon URL and additive depth estimate, matching PASS-069. Direct opening of https://mathworld.wolfram.com/Quandle.html and query-parameter variant ?ref=check returned access errors. Attempted Wayback CDX URL https://web.archive.org/cdx/search/cdx?url=mathworld.wolfram.com%2FQuandle.html&output=json also returned access error. No independently obtained live HTML or archived snapshot. Retain existing evidence as search-index-only and explicitly distinguish from independently confirmed editorial attribution. No new record.

### EXT-025: published abstract of the previously known Donahue paper

[aiXiv:2612.05928](https://aixiv.online/abs/2612.05928) — Alexander Stephen Donahue, Sharp Quadruple-Sphere Direct 4-AP-Free Sets, Explicit Deterministic Sub-3/5 Upper Bounds for Erdos Problem #160, and the All-Prime Cubic-Norm ABBA Obstruction in Zero-Mathlib Lean 4. Search text reports Zenodo publication December 15 and aiXiv indexing December 16, with DOI 10.5281/zenodo.25266238 and source revision 6571068ca899ed9aea5c73f80324eb55e8c4f068. Its abstract explicitly contrasts the author's deterministic polynomial upper bound with stronger external probabilistic subpolynomial bounds, identifying "555tery Lean+Mathlib PR #1" alongside Shi–Dong. The direct aiXiv open failed, but both search batches returned the attribution.

Read [the pinned original README](https://github.com/0thernes/erdos142-erdos160-upper-direct4ap/blob/6571068ca899ed9aea5c73f80324eb55e8c4f068/README.md) and its Honest Boundary Notice. It explicitly gives our draft's scale exp(C(log N)^(3/4)(loglog N)^(1/4)) and distinguishes its own k^5 <= 59049 N^3 bound. Original manuscript and bibliography already registered in EXT-025 / PASS-053; do not count the indexed abstract as a new paper, author, proof dependency or independent verification. Add supplemental publication-level evidence to EXT-025. No proof replay.

### Cairn C-58 snapshot discrepancy

Returned search text, marked crawled two weeks ago, reports "proof unverified", Reviews (0), Used by Nothing yet, and the original toolchain mismatch. This conflicts with the later reviews recorded in EXT-040/041 and other previous pass evidence; an old search snapshot cannot establish a current downgrade or removal. No registry reclassification on this basis.

## GitHub fresh activity and source discovery

Three issue searches (cap 25) with exclusions -author:555tery -user:555tery and updated:>=2026-12-18, for "555tery", "Pokulevskii", and "quandle-orbit-series", all returned zero. This is indexed search, not a full comment census.

Current-main checks:
- igor9silva/quandle-orbit-series a183299598da3f2d02b991491cf7218b5e90aee7, 12 Dec 18:47:15 UTC.
- 0thernes/quandle-orbit-conduit-frontier 4eb2a524aba87e943e79c3c9a5795c235d034c1f, 15 Dec 15:12:04 UTC, unchanged from PASS-068.
- Dugongue/MathProofs 154bc30645f37ab3b78e39b765bd46f593c53fae, 17 Dec 21:59:02 UTC, unchanged from PASS-069.
- srikant07-dev/erdos-142-progression-free-sets fd8646d0daa2bb3eaebae37962378fd58ee59442, 14 Dec 14:34:44 UTC, unchanged from previous audit.
- John-Colvin/By-The-Numbers 8c349e616843f74b870e47aae99f85515c0e5155, 16 Dec 17:09:47 UTC, unchanged.

No new main-revision evidence among those checked; no complete branch history or independent proof audit.

### Second-order Delphi route

The previously registered [Sirui Lu impact page](https://sirui-lu.com/projects/delphi/impact/) explicitly lists other projects using Delphi. Scoped GitHub code searches for "555tery" (cap 20) returned zero in each of techno-optimist/erdos-frontier-atlas, yqz314159265-cyber/ai-math-paper-gacha, mhenglein/TLCA-10-uniform-universal-generators, mikec-ai/math-research and yuiseki/LeanYuisekinLeftToSolve. Directly fetched README files of the first three (blobs fe5886e4d8487a3e4457a6d1ee8d4a24b704381e, e9fa36467bfe01f84d1386422a6d4daabbeadbbf, 4fdf122abfb7e039784ca112ba1fa916b907c67b respectively). No target handle, name, paper IDs, or Palomar number matched in those texts. TLCA project credits Xuyang Peng's distinct Hexagon paper 2612.01327v1; no demonstrated connection.

Followed the actual Atlas README's machine-readable registry links. At pinned main 362293db4abfcb2fae1de5ec56234acab7062928, fetched full [atlas/ai_results.json](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/atlas/ai_results.json), [atlas/ai_claims.json](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/atlas/ai_claims.json) and [atlas/plasma_claims.json](https://github.com/techno-optimist/erdos-frontier-atlas/blob/362293db4abfcb2fae1de5ec56234acab7062928/atlas/plasma_claims.json). Screened for handle, surname, repository, Palomar ID, C-58, three Hexagon IDs. One match in ai_results.json line 1623: the atlas's internal C-58 denotes an Euler finite-time singularity claim by Alpöge, Buckmaster and Coiculescu (arXiv:2611.26772, Nov 19). Read the surrounding actual entry (lines 1610–1665). It is an identifier collision, not Cairn C-58. No other matches in three datasets. No inference of absence from all other project files or alternate attribution forms.

## Outcome

One supplemental publication-level attribution within existing EXT-025; repeated index corroboration of SEC-009 without primary-source retrieval; one new second-order search route, with a rejected identifier collision. No new independent citation or research-use record, and no reclassification. Total 74; 14 research-use groups / 13 identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 9 secondary, 4 related, 1 technical. Limits: inaccessible direct MathWorld, Wayback and aiXiv pages, stale Cairn search snapshot, bounded GitHub and public-web indexing, no independent proof replay. No exhaustive coverage claim.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
