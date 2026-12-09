# External review and limitations

## N=21: Brandon Hilde

[Report](https://github.com/BrandonHilde/arc-chord-bench/tree/main/optimality-21) · [Issue review](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7394080175).

The reviewer reports reading/replaying the original argument and implementing the search separately (radial grid 300, different angle bounds, pruning and full-angle graph). All 36,208 classes of five profiles were excluded; 4,943 of 4,950 classes of the last profile were excluded; 3,449 fine boxes were excluded or localized. The exact local check certifies a feasible root and local minimum. The report also records 1,300 soundness tests and a Burnside count of 41,158 classes. It explicitly credits 555tery and discloses AI assistance. This is strong implementation corroboration, not independent derivation of the geometric argument, referee acceptance or complete Lean verification. The second program was written after inspecting the original, shares rational input, and relies on published smaller-order optima. Agreement with the reviewer's Lean upper-bound root interval is not an exact identification of the two algebraic numbers.

## N=22: Brandon Hilde

[Report](https://github.com/BrandonHilde/arc-chord-bench/tree/main/optimality-22) · [Issue review](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7399088809).

The reviewer replayed verify_upper.py, lower.py and verify_n22_algebraic.py. His distinct search ruled out all compositions except class 11405; his larger radial hull also passed the original lower.py exclusion at L. The report corroborates the 50-digit interval, not the stronger exact algebraic identification. The original triple-graph global kernel was not audited or replayed by him; refined tables above grid 300 in his implementation use double precision with a protective margin and exact spot checks. The local algebraic verifier was replayed but not audited in depth. Do not describe this as independent proof of exact global equality.

## N=23

[Original consolidated replay](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7411565004). No independent external verification located in the consulted record. This is author/AI-assisted same-source replay and exact arithmetic verification of stored certificates, not third-party validation.

## Scope of acknowledgment

The known packing configurations are credited to their original discoverers (see Packomania and prior literature). The claim here concerns optimality certification. No claim of priority over all literature, full proof-assistant verification, acceptance by Packomania or referee-reviewed publication is made.
