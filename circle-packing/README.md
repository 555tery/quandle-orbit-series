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
- [certificates/README.md](certificates/README.md): certificate inventory, provenance and direct download links for all ten public ZIP attachments.
- [SHA256SUMS](SHA256SUMS): expected hashes of the three original ZIP bundles.
- [EXTERNAL_REVIEW.md](EXTERNAL_REVIEW.md): external checks and limitations.

**Availability:** the original archives are hosted as public GitHub comment attachments: [N=21 ZIP](https://github.com/user-attachments/files/35836528/n21_exact_optimum_candidate_issue113.8.zip), [N=22 ZIP](https://github.com/user-attachments/files/35840056/n22_full_research.zip), and [all eight N=23 parts](certificates/README.md#public-download-links). Start with [download and integrity instructions](REPRODUCE.md#obtaining-and-checking-the-public-archives). The branch itself does not contain these large data files. The recorded hashes refer to the original monolithic archives; the published attachment bytes and the N=23 part layout have not been independently verified in this documentation update. Do not treat this package as a self-contained or independently replayed proof.

References: [Packomania](https://www.packomania.com/cci/cci.html), [nor's earlier computer-assisted proofs](https://nor-blog.pages.dev/posts/2026-10-11-circle-in-circle-packing-15-20/), [Zii Fave's 15-disk materials](https://github.com/ziifave/unequal-circle-proof/tree/main/problems/packing-15-equal-disks-in-a-circle), [Brandon Hilde's independent recheck](https://github.com/BrandonHilde/arc-chord-bench).
