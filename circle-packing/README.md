# Optimal packing of 21, 22 and 23 congruent disks in a disk

**Danil Pokulevskii (555tery), with AI assistance.** Review package assembled 9 December 2026 from the research in [issue #113](https://github.com/555tery/quandle-orbit-series/issues/113).

Let R_N be the least radius of a circular container holding N nonoverlapping unit disks. The contribution under review is the global lower bound for the previously known best packings, not the discovery of those packings.

| N | Candidate optimum (rounded) | Status |
|---|---|---|
| 21 | 5.2523174750102422915 | Exact algebraic optimum candidate; separate-code external recheck |
| 22 | 5.4397189590722134555 | 50-digit enclosure externally corroborated; exact local monotonicity certificate also exists; audit of entire chain pending |
| 23 | 5.5452042225748582685 | Exact algebraic optimum candidate; consolidated same-source replay, external audit pending |

The exact roots are defined by contact equations and isolating intervals, not by the rounded numbers. For N=22 the stronger equality is conditional on the global cover and the soundness of the local certificate's localization/continuation argument. Do not conflate an enclosure with exact equality. All statements are computer-assisted proof candidates, not referee-accepted or fully Lean-verified theorems.

## Review material

- [PROOF.pdf](PROOF.pdf): consolidated review manuscript and proof architecture (read alongside the detailed original notes).
- [REPRODUCE.md](REPRODUCE.md): commands, prerequisites and audit boundaries.
- [certificates/](certificates/): available source material and manifest of the original proof bundles.
- [SHA256SUMS](SHA256SUMS): expected hashes of the three original ZIP bundles.
- [EXTERNAL_REVIEW.md](EXTERNAL_REVIEW.md): external checks and limitations.

**Availability:** the original ZIP bundles are not yet hosted on this branch. The supplied text sources are not a substitute for those data archives; an end-to-end replay needs the exact bundles listed in the manifest. Please do not represent this package as self-contained until the archives have been uploaded and the complete replay has been performed.

References: [Packomania](https://www.packomania.com/cci/cci.html), [nor's earlier computer-assisted proofs](https://nor-blog.pages.dev/posts/2026-10-11-circle-in-circle-packing-15-20/), [Zii Fave's 15-disk materials](https://github.com/ziifave/unequal-circle-proof/tree/main/problems/packing-15-equal-disks-in-a-circle), [Brandon Hilde's independent recheck](https://github.com/BrandonHilde/arc-chord-bench).
