import Mathlib

/-! Matrix estimates for the actual local Newton certificate, in the
sup norm on finite real coordinate vectors. -/
namespace CirclePacking21.MatrixBounds

open Matrix
open scoped BigOperators

variable {n : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- A bound on every absolute row sum implies the operator sup norm bound. -/
theorem row_norm_bound (A : Mat n) (x : Vec n) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ i, (∑ j, |A i j|) ≤ K) :
    ‖A *ᵥ x‖ ≤ K * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg x))).2
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec_apply]
  unfold dotProduct
  calc
    |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |A i j| * |x j| := by simp only [abs_mul]
    _ ≤ ∑ j, |A i j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      have hj : ‖x j‖ ≤ ‖x‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg x)).1 le_rfl j
      rw [Real.norm_eq_abs] at hj
      exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖x‖ := by rw [Finset.sum_mul]
    _ ≤ K * ‖x‖ := mul_le_mul_of_nonneg_right (hA i) (norm_nonneg x)

/-- A small right-inverse defect proves that M has trivial kernel.
No determinant or numerical inverse is trusted. -/
theorem zero_kernel_of_right_defect (J M : Mat n) (eta : ℝ)
    (he0 : 0 ≤ eta) (he : eta < 1)
    (hE : ∀ i, (∑ j, |(1-J*M) i j|) ≤ eta)
    (x : Vec n) : M *ᵥ x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h := row_norm_bound (1-J*M) x eta he0 hE
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hx, Matrix.mulVec_zero, sub_zero] at h
    have hxnorm : ‖x‖ = 0 := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr he)
        (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hn))
      nlinarith
    exact norm_eq_zero.mp hxnorm
  · intro hx
    rw [hx, Matrix.mulVec_zero]

/-- The exact midpoint secant and a small left-inverse defect imply
the Newton map contraction inequality used by the Banach certificate. -/
theorem newton_difference (F : Vec n → Vec n) (M A : Mat n)
    (u v : Vec n) (eta : ℝ) (he0 : 0 ≤ eta)
    (hsec : F u - F v = A *ᵥ (u-v))
    (hE : ∀ i, (∑ j, |(1-M*A) i j|) ≤ eta) :
    ‖(u-M *ᵥ F u)-(v-M *ᵥ F v)‖ ≤ eta * ‖u-v‖ := by
  have h := row_norm_bound (1-M*A) (u-v) eta he0 hE
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    ← hsec, Matrix.mulVec_sub] at h
  have heq : (u-M *ᵥ F u)-(v-M *ᵥ F v) =
      (u-v)-(M *ᵥ F u-M *ᵥ F v) := by abel
  rw [heq]
  exact h

end CirclePacking21.MatrixBounds
