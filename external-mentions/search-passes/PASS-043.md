# PASS-043 — parallel abc reading editions, quantum and graph-theory leads

Date: 2026-12-16. Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-042, EXT-047, EXT-045, EXT-036, EXT-037, EXT-018, REV-004, EXT-016 and EXT-020. Baseline: 72 records, 14 primary groups / 13 external identifiers. Shifted emphasis to parallel Alpöge reading editions and less searched quantum/graph-theory contributions.

## Public web searches

Queries actually submitted:
- "555tery" mathematics citation after:2026-12-12 (7-day window)
- "Danil Pokulevskii" -site:github.com -site:hexagonmath.org -site:aixiv.online (30-day window)
- "Zachary J. Lewis" "signed displacements" Behrend (30-day window)
- "quandle-orbit-series" -site:github.com -site:github.io -site:nitter.gq (30-day window)
- "Pokulevskii" "biquandles" citation -site:hexagonmath.org (30-day window)
- "Pokulevskii" site:orcid.org OR site:datacite.org OR site:zenodo.org OR site:scholar.google.com (30-day window)
- "555tery" "Kourovka" "20.51" -site:github.com
- "555tery" "PeerSwap" -site:github.com
- "Pokulevskii" "Collatz" -site:github.com -site:hexagonmath.org
- "Pokulevskii" "signed displacement" -site:github.com
- "555tery" "circle" site:gitwal.com
- "Pokulevskii" site:mathoverflow.net OR site:mathstodon.xyz OR site:bsky.app OR site:reddit.com
- "alpoge" "555tery" -site:github.com
- "alpoge" "deobfuscated" "Davis" "certificate" -site:github.com
- "5.252317475010242291546" -site:github.com

Returned previously indexed [Optimization Problems 4c](https://teorth.github.io/optimizationproblems/constants/4c.html), [Cairn C-58](https://cairn-commons.com/claims/C-58), [aiXiv Q5.7 problem](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-on-extension-closure-of-orbit-series-q), [additive stabilization](https://aixiv.online/abs/2612.04320), [Pell filtrations](https://aixiv.online/abs/2612.05045), Delphi's Palomar catalogue, and already known Donahue references. Opened [Gitwal December 3 archive](https://gitwal.com/mentions?before=2026-12-03T21%3A02%3A12.000Z): item 6 explicitly identifies the packing-21 announcement as our own @EKapov post; not an external citation. Separate [SonnyChecksIn public audit page](https://gocheckyourself.org/audits/alpoge-abc-2026/) could not be accessed with the web tool. Domain-filtered search is not exhaustive database access.

## GitHub source searches and branch discovery

Code searches (cap 30): "15300546" "4194304" (30, capped and noisy); "folded-lift" "Cayley" (2, known lnv-louis novelty audit); "Witt" "555tery" (24, Davis and already known or unrelated records); "7278098855" (27, numeric noise); "7326142134" (408 timeout); "7323737392" (30, capped and noisy); "RecursiveGrid" "alpoge" (4, known Davis material). No new confirmed independent use.

Repository searches (cap 30): "PeerSwap" in:name,description,readme (30, many unrelated Lightning-network projects); "Hamiltonian" "Klein" "Cayley" in:readme (30, noisy); "entanglement-breaking" "capacity" in:readme pushed:>=2026-12-01 (14); "Alpoge" "deobfuscated" in:readme -user:1337isnot1337 -user:555tery (23).

GitHub public fetch rejected both forks endpoints for our main and Palomar repositories, so no fork census was performed. Branch listings succeeded for ZachL111/erdos-142 (main only, unchanged 8acc4d9f) and ogawa-tdu/open-math-agents (27 branches; codex/erdos142-planar and main at identical 0b89d092). Branch names alone do not establish new reuse.

## Parallel abc editions and verification

Direct README checks:
- [MichaelDevine/Alpoge-Anonymous-Claude](https://github.com/MichaelDevine/Alpoge-Anonymous-Claude): complete arithmetic corpus renaming and reported compilation. Also read [TWEET_DEOBFUSCATION.md](https://github.com/MichaelDevine/Alpoge-Anonymous-Claude/blob/HEAD/TWEET_DEOBFUSCATION.md), blob 329b26afd079706735dead53fdc01365be317984.
- [parcadei/Alpoge-Lean-Unlocked](https://github.com/parcadei/Alpoge-Lean-Unlocked): claims reversible semantic renaming. Also read [MASTER_BLUEPRINT.md](https://github.com/parcadei/Alpoge-Lean-Unlocked/blob/HEAD/MASTER_BLUEPRINT.md), blob 2d064899630d7c6fd5a9f3d17f97df0ee30afd96, and [READING_GUIDE.md](https://github.com/parcadei/Alpoge-Lean-Unlocked/blob/HEAD/READING_GUIDE.md), blob 2373c16d7752b24f0d4a5e984e1494876df393e6.
- [SonnyChecksIn/alpoge-abc-lean-deobfuscator](https://github.com/SonnyChecksIn/alpoge-abc-lean-deobfuscator): project-11 independent fetch/renaming and spine audit. Also read [DEOBFUSCATED-ABC-BLUEPRINT.md](https://github.com/SonnyChecksIn/alpoge-abc-lean-deobfuscator/blob/HEAD/DEOBFUSCATED-ABC-BLUEPRINT.md), blob 86a82a6846bafd6e0ca32d24e07e8fa851632f4a, and [STAGE1-STAGE2-BRIDGE-AUDIT.md](https://github.com/SonnyChecksIn/alpoge-abc-lean-deobfuscator/blob/HEAD/STAGE1-STAGE2-BRIDGE-AUDIT.md), blob c6bc00f5bf8f007249cb7772755170d530c46a71.
- [lawaligned/abc-conjecture](https://github.com/lawaligned/abc-conjecture) and [andreasholmstrom/Alpoge-Anonymous-Claude-20261215](https://github.com/andreasholmstrom/Alpoge-Anonymous-Claude-20261215). The latter's fetched README matches the Michael Devine text, so no separate independent contribution inferred.

The five additional source/guide files listed above were searched for our handle, name, Davis identifiers and exact original comment IDs; no matching attribution identified. README checks likewise found no direct credit. Shared use of the original MIT corpus does not establish dependence on our exposition. These are inspected source files, not a complete audit of every proof/module.

Rechecked Cinna Davis's newer revision 977e5f05e74bc255c797bf28c59a58208fe27573: [RATIONAL_ABC.md lines 155–159](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/977e5f05e74bc255c797bf28c59a58208fe27573/RATIONAL_ABC.md#L155-L159) retains the same named credit for our two earlier comments; [Integration/CertificateFromBalance.md](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/977e5f05e74bc255c797bf28c59a58208fe27573/Integration/CertificateFromBalance.md#L111) documents archive-content verification and links to our fork CI. The original archive verification was already described in EXT-037; this is corroboration at a later revision, not a distinct attribution group. RATIONAL_ABC_NOTES.md, PROGRESS.md and VERIFICATION.md at the same commit had no matching literal author handle/name in their fetched texts. No new mathematical theorem attributable to our original research established.

## Quantum and graph-theory screening

Read [muatfannajm-dot/physics-commons-pc359](https://github.com/muatfannajm-dot/physics-commons-pc359) and [hamzaab66/physics-commons-pc359](https://github.com/hamzaab66/physics-commons-pc359) README files: both address active error correction in linear field-mediated networks, not our REV-004 specific optical-capacity exponent refinement; no matching attribution in those files. Read [sacs-epfl/peerswap](https://github.com/sacs-epfl/peerswap) README for original protocol context; no evidence of incorporation of the EXT-018 quantitative correction. The original paper is dated 2024, not a new downstream work. No promotion of REV-004, EXT-018 or EXT-036.

## Outcome

No new confirmed external citation or use, no reclassification. 14 primary groups / 13 external identifiers; 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related and 1 technical = 72. One known attribution reconfirmed at a newer pinned revision. No mathematical replay. Limitations: rejected forks endpoints, one code-search timeout, capped noisy queries, inaccessible public audit website, limited indexed search coverage and mutable HEAD links for selected inspected guides (blob hashes recorded). No claim of exhaustive coverage.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
