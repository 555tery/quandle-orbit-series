import CirclePacking21LocalVector

/-! Explicit Jacobian of the fixed 37-coordinate system. This matches
the formula j in the integer local certificate, before scaling. -/
namespace CirclePacking21.LocalMatrix

open CirclePacking21.LocalVector CirclePacking21.MatrixBounds
open Matrix
open scoped BigOperators

def basis (p : Fin 19) (a : Fin 2) (k : Fin 37) : ℝ :=
  if index p a = k.val then 1 else 0

theorem coord_sum (x : V) (p : Fin 19) (a : Fin 2) :
    (∑ k : Fin 37, basis p a k * x k) = coord x p a := by
  unfold coord
  split
  · rename_i h
    let k₀ : Fin 37 := ⟨index p a,h⟩
    change _ = x k₀
    rw [Finset.sum_eq_single k₀]
    · simp [basis,k₀]
    · intro k _ hk
      have hn : index p a ≠ k.val := by
        intro he
        apply hk
        exact Fin.ext he.symm
      simp [basis,hn]
    · simp
  · rename_i h
    apply Finset.sum_eq_zero
    intro k _
    have hn : index p a ≠ k.val := by
      intro he
      apply h
      rw [he]
      exact k.isLt
    simp [basis,hn]

def eB (k : Fin 37) : ℝ := if k = 36 then 1 else 0

theorem b_sum (x : V) : (∑ k : Fin 37, eB k * x k) = x 36 := by
  simp [eB]

def J (x : V) : A := fun i k =>
  if h : i.val < 26 then
    let p := (contacts ⟨i.val,h⟩).1
    let q := (contacts ⟨i.val,h⟩).2
    2*(coord x p 0-coord x q 0)*(basis p 0 k-basis q 0 k) +
    2*(coord x p 1-coord x q 1)*(basis p 1 k-basis q 1 k)
  else
    let p := wallIndex i
    2*coord x p 0*basis p 0 k + 2*coord x p 1*basis p 1 k -
      2*x 36*eB k

theorem J_action (x d : V) : L x d = J x *ᵥ d := by
  funext i
  rw [Matrix.mulVec_apply]
  unfold dotProduct
  by_cases hi : i.val < 26
  · let p := (contacts ⟨i.val,hi⟩).1
    let q := (contacts ⟨i.val,hi⟩).2
    simp only [L,linearizedResidual,decode,J,dif_pos hi]
    change 2*(coord x p 0-coord x q 0)*(coord d p 0-coord d q 0) +
      2*(coord x p 1-coord x q 1)*(coord d p 1-coord d q 1) = _
    rw [← coord_sum d p 0,← coord_sum d q 0,← coord_sum d p 1,← coord_sum d q 1]
    simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change _ = J x i k * d k
    simp only [J,dif_pos hi]
    ring
  · let p := wallIndex i
    simp only [L,linearizedResidual,decode,J,dif_neg hi]
    change 2*coord x p 0*coord d p 0 + 2*coord x p 1*coord d p 1 -
      2*x 36*d 36 = _
    rw [← coord_sum d p 0,← coord_sum d p 1,← b_sum d]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change _ = J x i k * d k
    simp only [J,dif_neg hi]
    ring

/-- Concrete constants of the original coarse local root certificate.
The remaining premises are exactly scaled finite matrix comparisons. -/
theorem isolated_root (c : V) (M : A)
    (hM : ∀ i, (∑ j, |M i j|) ≤ 4772/1000)
    (hL : ∀ i, (∑ j, |(1-M*J c) i j|) ≤ 9/10^13)
    (hR : ∀ i, (∑ j, |(1-J c*M) i j|) ≤ 115/10^14)
    (hF : ‖M *ᵥ F c‖ ≤ 424/10^21) :
    ∃! z : V, z ∈ Metric.closedBall c (1/10^18) ∧ F z = 0 := by
  let K : NNReal := 1/100000000000
  have hK : K < 1 := by norm_num [K]
  have hM0 : ∀ d : V, M *ᵥ d = 0 ↔ d = 0 :=
    zero_kernel_of_right_defect (J c) M (115/10^14)
      (by norm_num) (by norm_num) hR
  apply CirclePacking21.Root.root_of_contraction F (fun d => M *ᵥ d)
    c (1/10^18) (424/10^21) K hM0 (by norm_num) hK
  · rw [dist_eq_norm,sub_sub_cancel_left]
    simpa using hF
  · norm_num [K]
  · intro u v hu hv
    have hu' : ‖u-c‖ ≤ 1/10^18 := by
      simpa [Metric.mem_closedBall,dist_eq_norm] using hu
    have hv' : ‖v-c‖ ≤ 1/10^18 := by
      simpa [Metric.mem_closedBall,dist_eq_norm] using hv
    rw [dist_eq_norm,dist_eq_norm]
    have h := newton_bound M (J c) c u v (1/10^18) (4772/1000)
      (9/10^13) (by norm_num) (by norm_num) (by norm_num)
      hu' hv' (J_action c) hM hL
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    norm_num [K]

#print axioms J_action
#print axioms isolated_root

end CirclePacking21.LocalMatrix
