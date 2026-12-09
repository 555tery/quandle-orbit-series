import CirclePacking21Data
import CirclePacking21LocalMatrix

/-! Transfer the already kernel-checked integer row certificates to
real matrix inequalities. The remaining identification is J0 = J c
and F0 = F c, i.e. correspondence of the two residual formulas. -/
namespace CirclePacking21.DataBridge

open CirclePacking21.MatrixBounds CirclePacking21.LocalVector
open Matrix
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev I := Fin 37

def c : V := fun i => (Data.xN.getD i.val 0 : ℝ)/(Data.D : ℝ)
def M : A := fun i k => (Data.m i.val k.val : ℝ)/(Data.MD : ℝ)
def J0 : A := fun i k => (Data.j i.val k.val : ℝ)/(Data.D : ℝ)
def F0 : V := fun i => (Data.f i.val : ℝ)/(Data.D : ℝ)^2

theorem Dpos : 0 < (Data.D : ℝ) := by norm_num [Data.D]
theorem MDpos : 0 < (Data.MD : ℝ) := by norm_num [Data.MD]

theorem sumRange_eq (n : ℕ) (g : ℕ → ℤ) :
    (List.range n).foldl (fun a k => a+g k) 0 = ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,Fin.sum_univ_castSucc]
    simpa using congrArg (fun a : ℤ => a+g n) ih

theorem sum37_eq (g : ℕ → ℤ) : Data.sum37 g = ∑ i : I, g i.val :=
  sumRange_eq 37 g

theorem absZ_cast (z : ℤ) : (Data.absZ z : ℝ) = |(z : ℝ)| := by
  cases z <;> simp [Data.absZ]

theorem sum_scaled (g : ℕ → ℤ) (d : ℝ) (hd : 0 < d) :
    (∑ i : I, |(g i.val : ℝ)/d|) =
      (Data.sum37 (fun k => Data.absZ (g k)) : ℝ)/d := by
  simp_rw [abs_div,abs_of_pos hd,← absZ_cast]
  rw [sum37_eq,Int.cast_sum,Finset.sum_div]

theorem row_checks (i : I) :
    Data.sum37 (fun k => Data.absZ (Data.m i.val k))*1000 < 4772*Data.MD ∧
    Data.sum37 (fun k => Data.absZ (Data.errMJ i.val k))*10^13 < 9*Data.D*Data.MD ∧
    Data.sum37 (fun k => Data.absZ (Data.errJM i.val k))*10^14 < 115*Data.D*Data.MD ∧
    Data.absZ (Data.residualM i.val)*10^21 < 424*Data.MD*Data.D^2 := by
  have h := Data.check_rows i
  simpa [Data.checkRow,and_assoc] using h

theorem M_bound (i : I) : (∑ k : I, |M i k|) ≤ 4772/1000 := by
  change (∑ k : I, |(Data.m i.val k.val : ℝ)/(Data.MD : ℝ)|) ≤ _
  rw [sum_scaled _ _ MDpos]
  apply (div_le_iff₀ MDpos).2
  have h : (Data.sum37 (fun k => Data.absZ (Data.m i.val k)) : ℝ)*1000
      ≤ 4772*(Data.MD : ℝ) := by exact_mod_cast (row_checks i).1.le
  linarith

theorem MJ_product (i k : I) :
    (M*J0) i k = (Data.sum37 (fun l => Data.m i.val l*Data.j l k.val) : ℝ)/
      ((Data.D : ℝ)*(Data.MD : ℝ)) := by
  rw [Matrix.mul_apply,sum37_eq,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  simp only [M,J0,Int.cast_mul]
  rw [div_mul_div_comm,mul_comm (Data.MD : ℝ) (Data.D : ℝ)]

theorem JM_product (i k : I) :
    (J0*M) i k = (Data.sum37 (fun l => Data.j i.val l*Data.m l k.val) : ℝ)/
      ((Data.D : ℝ)*(Data.MD : ℝ)) := by
  rw [Matrix.mul_apply,sum37_eq,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  simp only [M,J0,Int.cast_mul]
  rw [div_mul_div_comm]

theorem MJ_defect (i k : I) :
    (1-M*J0) i k = (Data.errMJ i.val k.val : ℝ)/
      ((Data.D : ℝ)*(Data.MD : ℝ)) := by
  rw [Matrix.sub_apply,MJ_product,Matrix.one_apply]
  unfold Data.errMJ
  push_cast
  by_cases h : i.val = k.val
  · have he : i = k := Fin.ext h
    simp [he]
    field_simp [Dpos.ne',MDpos.ne']
  · have he : i ≠ k := fun h' => h (congrArg Fin.val h')
    simp [h,he]

theorem JM_defect (i k : I) :
    (1-J0*M) i k = (Data.errJM i.val k.val : ℝ)/
      ((Data.D : ℝ)*(Data.MD : ℝ)) := by
  rw [Matrix.sub_apply,JM_product,Matrix.one_apply]
  unfold Data.errJM
  push_cast
  by_cases h : i.val = k.val
  · have he : i = k := Fin.ext h
    simp [he]
    field_simp [Dpos.ne',MDpos.ne']
  · have he : i ≠ k := fun h' => h (congrArg Fin.val h')
    simp [h,he]

theorem left_bound (i : I) : (∑ k : I, |(1-M*J0) i k|) ≤ 9/10^13 := by
  simp_rw [MJ_defect]
  rw [sum_scaled _ _ (mul_pos Dpos MDpos)]
  apply (div_le_iff₀ (mul_pos Dpos MDpos)).2
  have h : (Data.sum37 (fun k => Data.absZ (Data.errMJ i.val k)) : ℝ)*10^13
      ≤ 9*(Data.D : ℝ)*(Data.MD : ℝ) := by exact_mod_cast (row_checks i).2.1.le
  linarith

theorem right_bound (i : I) : (∑ k : I, |(1-J0*M) i k|) ≤ 115/10^14 := by
  simp_rw [JM_defect]
  rw [sum_scaled _ _ (mul_pos Dpos MDpos)]
  apply (div_le_iff₀ (mul_pos Dpos MDpos)).2
  have h : (Data.sum37 (fun k => Data.absZ (Data.errJM i.val k)) : ℝ)*10^14
      ≤ 115*(Data.D : ℝ)*(Data.MD : ℝ) := by exact_mod_cast (row_checks i).2.2.1.le
  linarith

theorem residual_product (i : I) :
    (M *ᵥ F0) i = (Data.residualM i.val : ℝ)/((Data.MD : ℝ)*(Data.D : ℝ)^2) := by
  rw [Matrix.mulVec_apply]
  unfold dotProduct Data.residualM
  rw [sum37_eq,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  simp only [M,F0,Int.cast_mul]
  rw [div_mul_div_comm]

theorem residual_bound : ‖M *ᵥ F0‖ ≤ 424/10^21 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro i
  rw [Real.norm_eq_abs,residual_product,abs_div,abs_of_pos (by positivity : 0 < (Data.MD : ℝ)*(Data.D : ℝ)^2),
    ← absZ_cast]
  apply (div_le_iff₀ (mul_pos MDpos (pow_pos Dpos 2))).2
  have h : (Data.absZ (Data.residualM i.val) : ℝ)*10^21
      ≤ 424*(Data.MD : ℝ)*(Data.D : ℝ)^2 := by exact_mod_cast (row_checks i).2.2.2.le
  linarith

theorem root_from_identification
    (hJ : J0 = CirclePacking21.LocalMatrix.J c) (hF : F0 = F c) :
    ∃! z : V, z ∈ Metric.closedBall c (1/10^18) ∧ F z = 0 := by
  apply CirclePacking21.LocalMatrix.isolated_root c M M_bound
  · rw [← hJ]
    exact left_bound
  · rw [← hJ]
    exact right_bound
  · rw [← hF]
    exact residual_bound

#print axioms root_from_identification

end CirclePacking21.DataBridge
