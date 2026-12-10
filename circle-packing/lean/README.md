# N=21 Lean development (incomplete)

This standalone Lake project uses the exact upstream packing predicate and
Lean version. It is separate from the repository's statement-only quandle
Lean project. No unconditional optimality or lower-bound certificate is
claimed. Source: [GLOBAL_EXACT.md](../certificates/n21/GLOBAL_EXACT.md).
The initial source contains no sorry, admit, custom axioms, or native_decide.

## Initial implementation
- radial projection, boundary lift, origin replacement (algebraic forms);
- rational path/positive-cycle exclusion;
- closed split and recursive coverage soundness;
- explicit 26 contact inequalities and 11 wall equations for N=21;
- quadratic secant identity and conditional local inverse-row sign theorem;
- packing monotonicity, conditional global-to-local composition, and
  upstream RadicalLowerBound target.

## Reconstructed local data and rational packing

`CirclePacking21Data.lean` reconstructs a new rational 37-vector and approximate
inverse from the rounded diagram in the fixed manuscript, rather than copying
the unavailable original JSON. The generating numerical inverse was a proposal;
all following checks were independently evaluated with exact signed integers.
The current Lean file encodes those same checks using ordinary `decide` (not
`native_decide`); its CI build is not yet confirmed.

- Proposed wall radius: 4.252317475010242291546032168083 (30 decimal places).
- Matrix row norm < 4.772; left and right inverse residual norms
  < 9e-13 and < 1.15e-12; correction norm < 4.24e-19.
- All 26 relevant entries of the approximate inverse row exceed 0.003358.
- `CirclePacking21Upper.lean` gives an explicit rational 21-center witness
  at R = 5.252317476, with strictly positive pair and containment margins.
  The integer inequalities were checked externally; the Lean proof is
  pending the current CI result. This is not a new numerical upper bound.

The first commit plus the CI workflow (07f3c6a90812f8ddaef5945bbd3b3dd464245653)
built successfully ([run 48404652261](https://github.com/555tery/quandle-orbit-series/actions/runs/48404652261)).
Later builds exposed a midpoint noncomputability issue and a rewrite issue;
both have been corrected in source. Do not claim that the newer revision
builds until its own CI succeeds.

## Outstanding obligations
1. Geometric reduction, including smaller-order bounds, cyclic order, angle
   constraints, four-corner interval bounds, and rigorous rounding.
2. Prove root coverage of all 41,158 dihedral classes; check every exclusion,
   interval contraction, and localization leaf, not only counters.
3. Check the enlarged-radius 13+8 cover, center replacement, 976 input boxes,
   596 localized boxes, and full angular-to-Cartesian transfer.
4. Connect the reconstructed (or original) rational vector and approximate
   inverse to real norm inequalities, prove contraction/root uniqueness, exact feasibility of all
   21 centers, and positivity of the inverse row on the local ball.
5. Discharge lower_from_localization and rational_lower_from_exact, and
   provide the exact upper-bound witness for the same isolated root.

Data archive: [N=21](https://github.com/user-attachments/files/35836528/n21_exact_optimum_candidate_issue113.8.zip),
SHA-256 30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290.
The archive was not accessible from the initial coding environment.

## Build
```sh
cd circle-packing/lean
lake update
lake exe cache get
lake build
```

Initial development is uncompiled until a successful build for the exact
commit is recorded. Do not submit this partial project as a certificate.


## Update after receiving the original archive (2026-12-10)

The uploaded ZIP was read and its SHA-256 was independently confirmed to
match the published archive. Running the original `audit_global.py` confirms
the saved bookkeeping: 41,158 classes, 41,151 excluded, seven localized.
Running `certify_lift.py` checks the 33,153 coarse angular table entries and
all listed threshold conditions at the enlarged radius. These executions
are not Lean proofs and are not a full global replay.

Independent rational re-evaluation of the original local certificate
(including a separately constructed central-difference Jacobian) confirms
the two contraction balls, inverse-row error and all 184 inactive
separations. The original 20-decimal upper witness was checked by integer
arithmetic and transcribed into `CirclePacking21OriginalUpper.lean`.

The previous reconstructed data, local secant and row perturbation
lemmas, Cartesian packing bridge and rounded upper bound
`CirclePacking21.upper_rational` all built successfully at commit
`411502a6059591a337234ea6adedc5f5ee7597e5` (run 48405915786).
The upper theorem has only the standard three axioms.

New modules (CI not yet confirmed at the time of this note):
- `CirclePacking21Global.lean`: exact max-plus closure and a checked
  split/cycle/localization certificate, conditional on the actual
  geometric bridge. The simple functional closure is a reference model,
  not an optimized replay of the complete search.
- `CirclePacking21Angle.lean`: four-corner cosine-law and wall-angle
  monotonicity lemmas for positive radii.
- `CirclePacking21Root.lean`: generic contraction/root criterion using
  Mathlib Banach fixed point, conditional on concrete metric inequalities.
- `generate_original_data.py`: hash-pinned importer of the original
  matrix, vector, refined center and rational isolated-disk direction;
  CI attempts to obtain the public ZIP and check generated Lean source.
- `CirclePacking21OriginalUpper.lean`: original rational packing at
  R = 5.25231747501024229198.

The global search still requires a trace exporter, sound treatment of
all radial/angle tests (including zero radii and impossible corners),
dihedral enumeration, existence-preserving origin replacement, verified
pruning and cover transfers, and an efficient kernel-checkable
implementation. A cycle-only reference checker is not the full archived
search. The exact root still requires the concrete real norm bridge.
No unconditional lower bound or exact global optimality is claimed.


## Explicit localization forest (2026-12-10)

Run from any working directory, with the pinned original ZIP:

    python export_n21_localization.py original.zip trace.json
    python verify_n21_localization.py trace.json

The second script independently checks the exported rational angle table,
positive cycles, splits, and inclusion leaves without importing the search
code. The export contains 976 roots, 407302 nodes (203163 splits, 203543
positive cycles, 596 inclusion leaves, zero wall-only leaves), 567 H and
13772 D entries. Independent exact replay passed; the 7873005-byte JSON
SHA-256 is `8a954368d46be19705d930aa045a5f24b4ceb9828b3da14814f09c2833840544`.
The verifier is an arithmetic audit, not a Lean kernel certificate; it
does not independently establish the initial cover or the polar geometry.
The Lean trace checker uses explicit cycles, with separate proofs per root
planned. The degree-22 and degree-38 cosine bounds and the trace checker
were added but their new CI runs have not yet been confirmed.


## Generated localization proofs (2026-12-10)

CI [48410096433](https://github.com/555tery/quandle-orbit-series/actions/runs/48410096433)
passed for the degree-22/38 cosine theorems and the explicit cycle/tree checker.
New modules Table, Chunk, Polar and PolarPilot connect the rational row
checks to real angular constraints and the first original box. Their
current compilation is not yet confirmed. The geometric interface
`Polar.Feasible` specifies an ordered polar representation with actual
pair separations and outer wall chains; deriving it from arbitrary
Cartesian packings with the canonical gap word is still an obligation.

The generator was executed locally on the hash-pinned JSON trace. After
fixing a pair-key indexing bug, full generation succeeded:
976 roots, 407302 nodes, 8357 bounded computational chunks (<=127 nodes),
7381 merge nodes, 8475 distinct used angle rows, 658 Lean source files.
A first-root smoke set with limit 3 also generated (2 chunks, 1 merge,
44 angle rows). This is source generation, not completed Lean checking.

    python3 generate_trace_lean.py trace.json generated --roots 0 --limit 3
    lake build
    bash check_generated.sh generated

Omit `--roots` for the complete forest. Use a fresh output directory for
each generation. The full run has not been compiled; the emitted source
files are about 66 MB before compression. The checker uses only ordinary
`decide` and proved composition, not native_decide. The final global
cover and local root/optimality bridges remain incomplete.


## Verification architecture (2026-12-10)

Do not port the search/optimization algorithm to Lean. The original Python
solver remains the certificate producer. Lean must check the resulting
data using a generic sound verifier, and prove the geometric reduction and
coverage independently of the producer. Saved success counters are not
certificates; if a complete event trace was not saved, export it by
instrumenting the original Python search.

The new linear replay format consists of the supplied rejection, split,
shave, origin, and tightening events. `Replay.runEvents` checks the events
against a pending-box stack, and `stream_chunk_exclusion` composes checked
consecutive segments through explicit intermediate stacks. Empty final
stack is required. The generator's `--stream-nodes` option emits data and
generic verifier applications rather than a separate mathematical proof
for each search node. This new path still needs successful CI confirmation.

Outstanding obligations: connect arbitrary Cartesian packings to the
canonical classes (including the smaller-packing lower bounds), certify
all exclusions and seven-class origin covers, verify the radial forest,
and preserve the full packing witnesses through angular/Cartesian
localization to discharge `Integration.GlobalLocalization`. Do not
interpret the successful local root and pilot checks as global optimality.
