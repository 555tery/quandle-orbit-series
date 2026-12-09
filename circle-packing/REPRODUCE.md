# Reproduction instructions

This is a review guide, not a claim that the branch already contains all inputs. Obtain the three original archives from the author; they are not yet uploaded here. Use the recorded hashes in SHA256SUMS before extraction. The hashes are from the original issue and external reports, not a new byte-level verification on this branch.

```sh
sha256sum -c SHA256SUMS
```

Use Python 3 with NumPy, Numba, mpmath and (for relevant search/proposal scripts) SciPy, and a C++17 compiler for the compiled search kernels. Record the exact versions and platform used. Do not use fast-math for any implementation requiring conservative numeric bounds. Verify integer overflow guards, split coverage and all saved frontier transfers. Numerical optimization may propose data; it is not the acceptance criterion.

## N=21

Extract the named ZIP, enter its n21_phase directory and read GLOBAL_EXACT.md (also preserved in this branch).

```sh
export NUMBA_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1
python certify_lift.py
python replay_global_exact.py
(cd upper_cover && python build_tables.py && python replay_cover.py && python localize.py)
python local_exact.py
python refine_root.py
(cd upper_cover && python angle_localize.py)
python audit_global.py
```

Expected: five profiles close (36,208 classes); 4,943 of 4,950 remaining classes excluded, seven localized; no pending branches; exact root and positive inverse-row bound; localization radius strictly less than certified local radius. The consolidated wrapper was assembled after the original component runs; Brandon reports independent search and local checks. See [detailed proof](certificates/n21/GLOBAL_EXACT.md) and [external review](EXTERNAL_REVIEW.md).

## N=22

Extract n22_full_research.zip. Locate the archive's own README and its verify_upper.py, lower.py, verify_n22_algebraic.py and required checkpoint/cover. Use the archive's recorded paths and arguments rather than inventing a new layout. The preserved [local verifier](certificates/n22/verify_n22_algebraic.py) expects a checkpoint ZIP containing n22_triple_cpp/fixed_cover/cover_11405_8388608.* and classes_22_13_9.npy.

```sh
python verify_n22_algebraic.py path/to/checkpoint.zip
```

Expected: 1,072,189 radial boxes, 536,095 and 536,094 mirror branches; the local verifier proves dF/dp_j < -1 for all 30 contact parameters, 64 < dF/dR < 72, and checks a root bracket with 31 contacts and 200 noncontacts. This script explicitly assumes completeness of the prior global cover. Run verify_upper.py and lower.py with the supplied archive instructions for the separate 50-digit enclosure. The proof of exact equality needs a checked bridge from the lifted global cover to the original radius and the parameter cube, and a sound continuation argument. Review the complete root-to-leaf coverage; the three final script runs alone do not establish it.

## N=23

Extract n23_global_optimality_review.zip. Read its PROOF.md and AUDIT.md first; copies are preserved here. Follow the original bundle's replay instructions. Rebuild the exact 128/256/512 angle tables, check all ten initial profiles, all 326 continuation/refinement batches, the 324-file provenance DAG, hull/support transfers and final branch certificates. Re-run the local algebraic verifier (verify_local23.py) and all exact rational final proof logs, without treating numerical LP solver output as evidence.

Expected: 123,501,444 C++ replay visits, 2,467,169 grid-512 boxes, all final frontiers empty; 24,520 final-stage visits with 978 strict lower-radius certificates. Original consolidated audit used individual executed commands; the assembled wrapper was not itself run end-to-end. See [proof](certificates/n23/PROOF.md) and [audit](certificates/n23/AUDIT.md).

## Acceptance criteria

A complete proof needs sound geometric reductions, complete coverage of every relevant branch, conservative rational/integer bounds, verified local root feasibility and a lower bound at the exact root, including the transition from the enlarged search radius to original-radius configurations. A replay with the same sources and an independently implemented search are distinct levels of evidence. Record failures, timeouts and missing inputs; none count as exclusions.
