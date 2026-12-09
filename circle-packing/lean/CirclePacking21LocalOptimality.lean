import CirclePacking21DataBridge

/-! Direct local optimality from a certified approximate inverse.
The Cartesian localization is sufficiently narrow that no exact
inverse-row construction is necessary. -/
namespace CirclePacking21.LocalOptimality

open CirclePacking21.LocalVector CirclePacking21.LocalMatrix
open CirclePacking21.MatrixBounds
open Matrix
open scoped BigOperators

theorem nonnegative_residual (x : V) (hx : LocalFeasible (decode x)) (i : Fin 37) :
    0 ≤ F x i := by
  by_cases hi : i.val < 26
  · exact residual_nonneg (decode x) hx i hi
  · change 0 ≤ residual (decode x) i
    rw [residual_zero (decode x) hx i (Nat.le_of_not_gt hi)]

theorem sum_ge_norm (r : V) (hr : ∀ i, 0 ≤ r i) :
    ‖r‖ ≤ ∑ i, r i := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => hr i))).2
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (hr i)]
  exact Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)

/-- The approximate inverse's radius row dominates the residual norm. -/
theorem radius_row_bound (x : V) (M : A) (hx : LocalFeasible (decode x))
    (hw : ∀ i : Fin 37, i.val < 26 → (3358 : ℝ)/1000000 ≤ M 36 i) :
    (3358 : ℝ)/1000000 * ‖F x‖ ≤ (M *ᵥ F x) 36 := by
  have hr := nonnegative_residual x hx
  calc
    _ ≤ (3358 : ℝ)/1000000 * (∑ i, F x i) :=
      mul_le_mul_of_nonneg_left (sum_ge_norm _ hr) (by norm_num)
    _ = ∑ i, ((3358 : ℝ)/1000000) * F x i := by rw [Finset.mul_sum]
    _ ≤ (M *ᵥ F x) 36 := by
      rw [Matrix.mulVec_apply]
      change _ ≤ ∑ i, M 36 i * F x i
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val < 26
      · exact mul_le_mul_of_nonneg_right (hw i hi) (hr i)
      · have hz : F x i = 0 :=
          residual_zero (decode x) hx i (Nat.le_of_not_gt hi)
        rw [hz,mul_zero,mul_zero]

/-- A feasible x in the 10^-6 ball cannot have a smaller radius than
the exact root z in that ball. The error in using the approximate
inverse is at most 0.0005 times the residual sup norm; the positive
radius row has margin 0.003358. -/
theorem local_minimum (c z x : V) (M : A)
    (hz : F z = 0) (hx : LocalFeasible (decode x))
    (hxc : ‖x-c‖ ≤ 1/10^6) (hzc : ‖z-c‖ ≤ 1/10^6)
    (hM : ∀ i, (∑ j, |M i j|) ≤ 4772/1000)
    (hL : ∀ i, (∑ j, |(1-M*J c) i j|) ≤ 9/10^13)
    (hw : ∀ i : Fin 37, i.val < 26 → (3358 : ℝ)/1000000 ≤ M 36 i) :
    z 36 ≤ x 36 := by
  let d := x-z
  let r := F x
  let m := M *ᵥ r
  have hraw := newton_bound M (J c) c x z (1/10^6) (4772/1000)
    (9/10^13) (by norm_num) (by norm_num) (by norm_num)
    hxc hzc (J_action c) hM hL
  rw [hz,Matrix.mulVec_zero,sub_zero] at hraw
  have hid : (x-M *ᵥ F x)-z = d-m := by
    dsimp [d,m,r]
    abel
  rw [hid] at hraw
  have he : ‖d-m‖ ≤ (1/10000 : ℝ)*‖d‖ := by
    apply hraw.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    norm_num
  have hm : ‖m‖ ≤ (4772/1000 : ℝ)*‖r‖ :=
    row_norm_bound M r (4772/1000) (by norm_num) hM
  have hd : ‖d‖ ≤ 5*‖r‖ := by
    have htri := norm_add_le (d-m) m
    rw [sub_add_cancel] at htri
    linarith [norm_nonneg r]
  have hsmall : ‖d-m‖ ≤ (5/10000 : ℝ)*‖r‖ :=
    he.trans (by
      have hh := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 1/10000)
      linarith)
  have hb : |d 36-m 36| ≤ (5/10000 : ℝ)*‖r‖ := by
    have hp := (pi_norm_le_iff_of_nonneg (norm_nonneg (d-m))).1 le_rfl (36 : Fin 37)
    rw [Real.norm_eq_abs] at hp
    exact hp.trans hsmall
  have hr := radius_row_bound x M hx hw
  change (3358 : ℝ)/1000000 * ‖r‖ ≤ m 36 at hr
  have hneg := (abs_le.mp hb).1
  have hdnonneg : 0 ≤ d 36 := by linarith [norm_nonneg r]
  change 0 ≤ x 36-z 36 at hdnonneg
  linarith

#print axioms local_minimum

/-- Apply the direct sign theorem to the checked reconstructed data. -/
theorem reconstructed_local_minimum :
    ∃ z : V, F z = 0 ∧
      (5252317475 : ℝ)/1000000000 < 1+z 36 ∧
      1+z 36 < (52523174751 : ℝ)/10000000000 ∧
      ∀ x : V, LocalFeasible (decode x) →
        ‖x-DataBridge.c‖ ≤ 1/10^6 → z 36 ≤ x 36 := by
  obtain ⟨z,hz,_⟩ := DataBridge.root_exists_unique
  obtain ⟨hl,hu⟩ := DataBridge.root_radius_interval z hz.1
  refine ⟨z,hz.2,hl,hu,?_⟩
  intro x hx hxc
  have hzc : ‖z-DataBridge.c‖ ≤ 1/10^18 := by
    simpa [Metric.mem_closedBall,dist_eq_norm] using hz.1
  apply local_minimum DataBridge.c z x DataBridge.M hz.2 hx hxc
    (hzc.trans (by norm_num)) DataBridge.M_bound
  · rw [← DataBridge.J_identified]
    exact DataBridge.left_bound
  · exact DataBridge.radius_row_positive

#print axioms reconstructed_local_minimum

end CirclePacking21.LocalOptimality
