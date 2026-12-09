# Reproduction instructions

This is a review guide, not a claim that the branch itself contains all proof inputs or that an independent end-to-end replay has been completed.

## Obtaining and checking the public archives

The [certificate inventory](certificates/README.md#public-download-links) lists every direct download and its original GitHub comment. Run the following from a shell in a writable workspace (Linux or macOS with Git, curl, Python 3 and unzip). To reproduce a cited version, check out its exact commit instead of the moving branch tip.

```sh
git clone --branch circle-packing --single-branch https://github.com/555tery/quandle-orbit-series.git
cd quandle-orbit-series/circle-packing
mkdir -p downloads
cd downloads
```

Download the ten attachments under their canonical filenames. The commands follow redirects and fail on HTTP errors; a failed download is not a successful verification.

```sh
curl -fL --retry 3 -o 'n21_exact_optimum_candidate_issue113.zip' 'https://github.com/user-attachments/files/35836528/n21_exact_optimum_candidate_issue113.8.zip'
curl -fL --retry 3 -o 'n22_full_research.zip' 'https://github.com/user-attachments/files/35840056/n22_full_research.zip'
curl -fL --retry 3 -o 'N23_proof_part_01_of_08.zip' 'https://github.com/user-attachments/files/35871499/N23_proof_part_01_of_08.zip'
curl -fL --retry 3 -o 'N23_proof_part_02_of_08.zip' 'https://github.com/user-attachments/files/35871494/N23_proof_part_02_of_08.zip'
curl -fL --retry 3 -o 'N23_proof_part_03_of_08.zip' 'https://github.com/user-attachments/files/35871498/N23_proof_part_03_of_08.zip'
curl -fL --retry 3 -o 'N23_proof_part_04_of_08.zip' 'https://github.com/user-attachments/files/35871497/N23_proof_part_04_of_08.zip'
curl -fL --retry 3 -o 'N23_proof_part_05_of_08.zip' 'https://github.com/user-attachments/files/35871493/N23_proof_part_05_of_08.zip'
curl -fL --retry 3 -o 'N23_proof_part_06_of_08.zip' 'https://github.com/user-attachments/files/35871495/N23_proof_part_06_of_08.zip'
curl -fL --retry 3 -o 'N23_proof_part_07_of_08.zip' 'https://github.com/user-attachments/files/35871492/N23_proof_part_07_of_08.zip'
curl -fL --retry 3 -o 'N23_proof_part_08_of_08.zip' 'https://github.com/user-attachments/files/35871496/N23_proof_part_08_of_08.zip'
```

Check N=21 and N=22 against the recorded SHA-256 values before extraction. From the downloads directory:

```sh
# Linux
grep -E '  (n21_exact_optimum_candidate_issue113|n22_full_research)\.zip$' ../SHA256SUMS | sha256sum -c -
# macOS alternative (run instead of the Linux command)
grep -E '  (n21_exact_optimum_candidate_issue113|n22_full_research)\.zip$' ../SHA256SUMS | shasum -a 256 -c -
```

Only proceed if both checks report OK. A mismatch may indicate a different archive version; stop and resolve it against the source record, rather than changing the expected hash. Test ZIP integrity and extract into separate directories:

```sh
unzip -t n21_exact_optimum_candidate_issue113.zip
unzip -t n22_full_research.zip
unzip -n n21_exact_optimum_candidate_issue113.zip -d n21
unzip -n n22_full_research.zip -d n22
```

### N=23: eight published parts

The source record describes an original 141,921,638-byte ZIP, while the [public PR comment](https://github.com/lefttosolve2/open-math-agents/pull/185910#issuecomment-7412317433) attaches eight files. The exact split format has not been established by this documentation update. Do not assume concatenating files with a .zip extension is correct.

Inspect the parts first:

```sh
for f in N23_proof_part_*_of_08.zip; do
  echo "=== $f ==="
  unzip -l "$f"
  unzip -t "$f"
done
```

- If the parts are independent ZIP archives containing subsets of the proof files, extract them into separate directories, inspect their relative paths and any included manifest, and merge the intended directory trees without silently overwriting conflicting files. Preserve the original relative paths. Identical duplicate files are harmless; different files with the same path require resolution against the original source record.
- If the parts are wrappers containing chunks of the original ZIP, extract the chunks and follow the included split manifest or instructions. If they are raw byte chunks, join in numeric order. Do not join independent ZIP archives as if they were raw chunks.
- For any reconstruction claiming to be the original monolithic ZIP, verify the exact expected size and SHA-256 before extraction. For a collection of independently packaged files, the original ZIP hash is not a hash of the extracted tree; instead, verify any supplied internal file manifest and report that the original ZIP byte identity has not been established.

If a monolithic file has been reconstructed, save it as n23_global_optimality_review.zip in downloads and run:

```sh
# Linux; on macOS replace sha256sum with shasum -a 256
grep '  n23_global_optimality_review.zip$' ../SHA256SUMS | sha256sum -c -
unzip -t n23_global_optimality_review.zip
unzip -n n23_global_optimality_review.zip -d n23
```

If no monolithic reconstruction is possible, keep the eight original parts, record their locally computed hashes for future comparisons, and check the extracted files against any archive-internal SHA256SUMS manifest from its documented working directory. ZIP integrity alone is not proof that the uploaded parts match the original source bundle. If the manifest or the part layout is missing or inconsistent, contact the author using [issue #113](https://github.com/555tery/quandle-orbit-series/issues/113); do not claim full reproducibility.

## Environment and replay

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

Use the verified monolithic archive or the checked extracted tree obtained from the eight parts above. Read its PROOF.md and AUDIT.md first; copies are preserved here. Follow the original bundle's replay instructions. Rebuild the exact 128/256/512 angle tables, check all ten initial profiles, all 326 continuation/refinement batches, the 324-file provenance DAG, hull/support transfers and final branch certificates. Re-run the local algebraic verifier (verify_local23.py) and all exact rational final proof logs, without treating numerical LP solver output as evidence.

Expected: 123,501,444 C++ replay visits, 2,467,169 grid-512 boxes, all final frontiers empty; 24,520 final-stage visits with 978 strict lower-radius certificates. Original consolidated audit used individual executed commands; the assembled wrapper was not itself run end-to-end. See [proof](certificates/n23/PROOF.md) and [audit](certificates/n23/AUDIT.md).

## Acceptance criteria

A complete proof needs sound geometric reductions, complete coverage of every relevant branch, conservative rational/integer bounds, verified local root feasibility and a lower bound at the exact root, including the transition from the enlarged search radius to original-radius configurations. A replay with the same sources and an independently implemented search are distinct levels of evidence. Record failures, timeouts and missing inputs; none count as exclusions.
