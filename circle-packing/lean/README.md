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
