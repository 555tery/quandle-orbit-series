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

## Outstanding obligations
1. Geometric reduction, including smaller-order bounds, cyclic order, angle
   constraints, four-corner interval bounds, and rigorous rounding.
2. Prove root coverage of all 41,158 dihedral classes; check every exclusion,
   interval contraction, and localization leaf, not only counters.
3. Check the enlarged-radius 13+8 cover, center replacement, 976 input boxes,
   596 localized boxes, and full angular-to-Cartesian transfer.
4. Formalize the explicit rational vector and approximate inverse from the
   original archive, contraction/root uniqueness, exact feasibility of all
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
