import CirclePacking21Data
import CirclePacking21LocalMatrix

/-! Transfer the already kernel-checked integer row certificates to
real matrix inequalities. The remaining identification is J0 = J c
and F0 = F c, i.e. correspondence of the two residual formulas. -/
namespace CirclePacking21.DataBridge

noncomputable section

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
  cases z with
  | ofNat n => simp [Data.absZ]
  | negSucc n =>
    simp [Data.absZ]
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    ring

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
    simp [h,he,neg_div]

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
    simp [h,he,neg_div]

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
  change ((Data.m i.val k.val : ℝ)/(Data.MD : ℝ))*F0 k = _
  simp only [F0,Int.cast_mul]
  rw [div_mul_div_comm]

theorem residual_bound : ‖M *ᵥ F0‖ ≤ 424/10^21 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro i
  rw [Real.norm_eq_abs,residual_product,abs_div,abs_of_pos (mul_pos MDpos (pow_pos Dpos 2)),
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

/-! Identification of the scaled integer formulas with the actual
polynomial system; no 37-by-37 numerical equality is assumed. -/

theorem index_match (p : Fin 19) (a : Fin 2) :
    index p a = Data.idx p.val a.val := rfl

theorem index_le (p : Fin 19) (a : Fin 2) : index p a ≤ 37 := by
  fin_cases p <;> fin_cases a <;> decide

theorem coord_scaled (p : Fin 19) (a : Fin 2) :
    coord c p a = (Data.coord p.val a.val : ℝ)/(Data.D : ℝ) := by
  unfold coord
  split
  · simp only [c,Data.coord,← index_match]
  · rename_i h
    have he : index p a = 37 := by have hh := index_le p a; omega
    rw [Data.coord,← index_match,he]
    have hz : Data.xN.getD 37 0 = 0 := by decide
    simp [hz]

theorem basis_scaled (p : Fin 19) (a : Fin 2) (k : I) :
    (Data.basis p.val a.val k.val : ℝ) = LocalMatrix.basis p a k := by
  unfold Data.basis LocalMatrix.basis
  rw [← index_match]
  split <;> simp

theorem coord_scaled0 (p : Fin 19) :
    coord c p 0 = (Data.coord p.val 0 : ℝ)/(Data.D : ℝ) := by
  simpa using coord_scaled p 0

theorem coord_scaled1 (p : Fin 19) :
    coord c p 1 = (Data.coord p.val 1 : ℝ)/(Data.D : ℝ) := by
  simpa using coord_scaled p 1

theorem basis_scaled0 (p : Fin 19) (k : I) :
    (Data.basis p.val 0 k.val : ℝ) = LocalMatrix.basis p 0 k := by
  simpa using basis_scaled p 0 k

theorem basis_scaled1 (p : Fin 19) (k : I) :
    (Data.basis p.val 1 k.val : ℝ) = LocalMatrix.basis p 1 k := by
  simpa using basis_scaled p 1 k

theorem pair_indices (i : Fin 26) :
    Data.pairs.getD i.val (0,0) =
      ((contacts i).1.val,(contacts i).2.val) := by
  fin_cases i <;> decide

theorem b_scaled : c 36 = (Data.xB : ℝ)/(Data.D : ℝ) := rfl

theorem wall_scaled (k : I) :
    ((if k.val = 36 then 2*Data.xB else 0 : ℤ) : ℝ) =
      2*(Data.xB : ℝ)*LocalMatrix.eB k := by
  by_cases h : k.val = 36
  · have hk : k = 36 := Fin.ext h
    simp [h,hk,LocalMatrix.eB]
  · have hk : k ≠ 36 := fun e => h (congrArg Fin.val e)
    simp [h,hk,LocalMatrix.eB]

theorem F_identified : F0 = F c := by
  funext i
  by_cases h : i.val < 26
  · have hp := pair_indices ⟨i.val,h⟩
    simp only [F0,Data.f,if_pos h,hp,F,residual,dif_pos h,gap,decode,coord_scaled0,coord_scaled1]
    push_cast
    field_simp [Dpos.ne'] <;> ring
  · have hwall : (wallIndex i).val = i.val-26+8 := rfl
    simp only [F0,Data.f,if_neg h,F,residual,dif_neg h,normSq,decode,coord_scaled0,coord_scaled1,
      hwall,b_scaled]
    push_cast
    field_simp [Dpos.ne'] <;> ring

theorem J_identified : J0 = LocalMatrix.J c := by
  ext i k
  by_cases h : i.val < 26
  · have hp := pair_indices ⟨i.val,h⟩
    simp only [J0,Data.j,if_pos h,hp,LocalMatrix.J,dif_pos h,coord_scaled0,coord_scaled1]
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,basis_scaled0,basis_scaled1]
    field_simp [Dpos.ne'] <;> ring
  · have hwall : (wallIndex i).val = i.val-26+8 := rfl
    simp only [J0,Data.j,if_neg h,LocalMatrix.J,dif_neg h,coord_scaled0,coord_scaled1,hwall,b_scaled]
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,basis_scaled0,basis_scaled1,wall_scaled]
    have h0 := basis_scaled0 (wallIndex i) k
    have h1 := basis_scaled1 (wallIndex i) k
    rw [hwall] at h0 h1
    rw [h0,h1]
    field_simp [Dpos.ne'] <;> ring

theorem root_exists_unique :
    ∃! z : V, z ∈ Metric.closedBall c (1/10^18) ∧ F z = 0 :=
  root_from_identification J_identified F_identified

#print axioms root_exists_unique

theorem radius_row_positive (i : I) (hi : i.val < 26) :
    (3358 : ℝ)/1000000 ≤ M 36 i := by
  have h := Data.positive_proposal_row ⟨i.val,hi⟩
  have h' : (3358 : ℝ)*(Data.MD : ℝ) ≤ (Data.m 36 i.val : ℝ)*1000000 := by
    exact_mod_cast h.le
  change (3358 : ℝ)/1000000 ≤ (Data.m 36 i.val : ℝ)/(Data.MD : ℝ)
  apply (le_div_iff₀ MDpos).2
  linarith

theorem root_radius_interval (z : V) (hz : z ∈ Metric.closedBall c (1/10^18)) :
    (5252317475 : ℝ)/1000000000 < 1+z 36 ∧
      1+z 36 < (52523174751 : ℝ)/10000000000 := by
  have hnorm : ‖z-c‖ ≤ 1/10^18 := by
    simpa [Metric.mem_closedBall,dist_eq_norm] using hz
  have hd := (b_diff_le z c).trans hnorm
  rw [b_scaled] at hd
  have hm := Data.radius_proposal_margin
  have h1 : (5252317475 : ℝ)*(Data.D : ℝ) <
      ((Data.xB : ℝ)+(Data.D : ℝ)-10^12)*10^9 := by exact_mod_cast hm.1
  have h2 : ((Data.xB : ℝ)+(Data.D : ℝ)+10^12)*10^10 <
      (52523174751 : ℝ)*(Data.D : ℝ) := by exact_mod_cast hm.2
  have hD : (Data.D : ℝ) = 10^30 := by norm_num [Data.D]
  rw [hD] at hd h1 h2
  obtain ⟨hl,hu⟩ := abs_le.mp hd
  constructor <;> linarith

end

end CirclePacking21.DataBridge
