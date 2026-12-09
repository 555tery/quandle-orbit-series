import CirclePacking21Chunk

/-! From certified rational table rows to the necessary real-angle
constraints of the seven-core cyclic pattern. The remaining geometric
interface is an ordered polar representation (including its wall chains),
not the max-plus inequalities themselves. -/
namespace CirclePacking21.Polar

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.Table
open CirclePacking21.Cosine CirclePacking21.Chunk
open scoped BigOperators

noncomputable def k : ℝ := (q : ℝ) / (grid : ℝ)
noncomputable def rad (x : ℝ) : ℝ := k*x
noncomputable def scale : ℝ := (S : ℝ)

theorem k_pos : 0 < k := by norm_num [k,q,grid]
theorem scale_pos : 0 < scale := by norm_num [scale,S]
theorem B_ge : (2 : ℝ) ≤ (B : ℝ) := by norm_num [B]

theorem radius_cast (i : ℤ) : (radius i : ℝ) = rad (i : ℝ) := by
  simp [radius,rad,k] <;> ring

theorem angle_cast (w : ℤ) : (angle w : ℝ) = (w : ℝ)/scale := by
  simp [angle,scale]

theorem radius_nonneg (i : ℤ) (hi : 0 ≤ i) : 0 ≤ radius i := by
  have h : (0 : ℝ) ≤ (radius i : ℝ) := by
    rw [radius_cast]
    exact mul_nonneg k_pos.le (by exact_mod_cast hi)
  exact_mod_cast h

theorem valid_zero (r s : ℚ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    validAngle r s (angle 0) := by
  refine ⟨hr,hs,?_,Or.inl ?_⟩ <;> norm_num [angle]

theorem valid_symm (r s a : ℚ) (h : validAngle r s a) :
    validAngle s r a := by
  obtain ⟨hr,hs,ha,hc⟩ := h
  refine ⟨hs,hr,ha,?_⟩
  rcases hc with hz | himp | ⟨hrp,hsp,hpi,hpoly⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr ⟨hsp,hrp,hpi,by nlinarith⟩)

theorem wall_lookup (h : HTable) (hh : ∀ e ∈ h, wallOK e)
    (i : ℤ) (hi : 0 ≤ i) :
    validAngle (radius i) B (angle (H h i)) := by
  exact lookup_sound (fun j w => wallOK (j,w)) h i
    (valid_zero _ _ (radius_nonneg i hi) (by norm_num [B])) hh

theorem pair_lookup (d : DTable) (hd : ∀ e ∈ d, pairOK e)
    (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    validAngle (radius i) (radius j) (angle (D d i j)) := by
  have h := lookup_sound (fun p w => pairOK (p,w)) d (min i j,max i j)
    (valid_zero _ _ (radius_nonneg _ (le_min hi hj))
      (radius_nonneg _ (hi.trans (le_max_left _ _)))) hd
  change validAngle (radius (min i j)) (radius (max i j))
    (angle (D d i j)) at h
  rcases le_total i j with hij | hji
  · simpa [min_eq_left hij,max_eq_right hij] using h
  · rw [min_eq_right hji,max_eq_left hji] at h
    exact valid_symm _ _ _ h

theorem wall_angle (l : ℚ) (r theta : ℝ) (a : ℚ)
    (hl : (l : ℝ) ≤ r) (hupper : r^2 ≤ (B : ℝ)^2-4)
    (ht : 0 ≤ theta)
    (hsep : 4 ≤ sqDist r (B : ℝ) (Real.cos theta))
    (ha : validAngle l B a) : (a : ℝ) ≤ theta := by
  obtain ⟨hl0,hB0,ha0,hc⟩ := ha
  rcases hc with hz | himp | ⟨hlp,hBp,hpi,hpol⟩
  · simpa [hz] using ht
  · have h0 : (0 : ℝ) ≤ l := by exact_mod_cast hl0
    have h1 : (l : ℝ)+(B : ℝ) < 2 := by exact_mod_cast himp
    linarith [B_ge]
  · have h0 : (0 : ℝ) < l := by exact_mod_cast hlp
    have hB : (0 : ℝ) < B := by linarith [B_ge]
    have hr : 0 < r := h0.trans_le hl
    have hprod : (l : ℝ)*r ≤ (B : ℝ)^2-4 := by
      calc
        _ ≤ r*r := mul_le_mul_of_nonneg_right hl hr.le
        _ ≤ _ := by nlinarith
    have hcos := rat38_sound a (poly38 a) ha0 hpi le_rfl
    have hpol' : (l : ℝ)^2+(B : ℝ)^2-4 ≤
        2*(l : ℝ)*(B : ℝ)*((poly38 a : ℚ) : ℝ) := by exact_mod_cast hpol
    have hdiv : CirclePacking21.Angle.law (l : ℝ) (B : ℝ) ≤ Real.cos (a : ℝ) := by
      unfold CirclePacking21.Angle.law
      apply (div_le_iff₀ (show 0 < 2*(l : ℝ)*(B : ℝ) by positivity)).2
      have hp := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2*(l : ℝ)*(B : ℝ) by positivity)
      nlinarith
    have hsep' : Real.cos theta ≤ CirclePacking21.Angle.law r (B : ℝ) := by
      unfold CirclePacking21.Angle.law
      apply (le_div_iff₀ (show 0 < 2*r*(B : ℝ) by positivity)).2
      unfold sqDist at hsep
      nlinarith
    have hapi : (a : ℝ) ≤ Real.pi := by
      have hp : (a : ℝ) ≤ ((314159265358979323846 / 100000000000000000000 : ℚ) : ℝ) := by
        exact_mod_cast hpi
      norm_num at hp
      linarith [Real.pi_gt_d20]
    exact CirclePacking21.Angle.angle_lower_of_cos _ _ _
      ht hapi
      (hsep'.trans (CirclePacking21.Angle.wall_cos_antitone _ _ _ hB h0 hl hprod)) hdiv

/-- An oriented polar arc with n consecutive outer-to-outer steps.
All the separations are geometric squared-distance inequalities. -/
structure WallChain (r s gap : ℝ) (n : ℕ) where
  first : ℝ
  last : ℝ
  middle : Fin n → ℝ
  first_nonneg : 0 ≤ first
  last_nonneg : 0 ≤ last
  middle_nonneg : ∀ i, 0 ≤ middle i
  first_sep : 4 ≤ sqDist r (B : ℝ) (Real.cos first)
  last_sep : 4 ≤ sqDist s (B : ℝ) (Real.cos last)
  middle_sep : ∀ i, 4 ≤ sqDist (B : ℝ) (B : ℝ) (Real.cos (middle i))
  sum_le : first+last+(∑ i, middle i) ≤ gap

noncomputable def arc (t : Fin 7 → ℝ) (i j : Fin 7) : ℝ :=
  t j - t i + (if j < i then 2*Real.pi else 0)

def nSteps (i j : Fin 7) : ℕ := (arcCount i j-1).toNat

theorem nSteps_cast (i j : Fin 7) (hij : i ≠ j) :
    (nSteps i j : ℤ) = arcCount i j-1 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- This is the ordered polar representation of a feasible radial vector.
The map from Cartesian packings with the stated cyclic gap word to this
predicate remains an explicit obligation. -/
def Feasible (x : Fin 7 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ rad (x i)^2 ≤ (B : ℝ)^2-4) ∧
  ∃ t : Fin 7 → ℝ, ∀ i j, i ≠ j →
    0 ≤ arc t i j ∧
    4 ≤ sqDist (rad (x i)) (rad (x j)) (Real.cos (arc t i j)) ∧
    Nonempty (WallChain (rad (x i)) (rad (x j)) (arc t i j) (nSteps i j))

theorem box_bounds (b : Box 7) (x : Fin 7 → ℝ) (hx : InBox b x)
    (h0 : ∀ i, 0 ≤ x i) (i : Fin 7) :
    (radius (lo b i) : ℝ) ≤ rad (x i) ∧
      rad (x i) ≤ (radius (hi b i) : ℝ) := by
  rw [radius_cast,radius_cast]
  unfold rad lo hi
  constructor
  · apply mul_le_mul_of_nonneg_left _ k_pos.le
    rcases le_total (0:ℤ) (b.lo i) with h | h
    · rw [max_eq_right h]
      exact (hx i).1
    · rw [max_eq_left h]
      simpa using h0 i
  · apply mul_le_mul_of_nonneg_left _ k_pos.le
    have hu : (b.hi i : ℝ) ≤ ((max 0 (b.hi i) : ℤ) : ℝ) := by
      exact_mod_cast le_max_right (0:ℤ) (b.hi i)
    exact (hx i).2.trans hu

theorem pair_bound (d : DTable) (hd : ∀ e ∈ d, pairOK e)
    (b : Box 7) (x : Fin 7 → ℝ) (hx : InBox b x) (h0 : ∀ i, 0 ≤ x i)
    (i j : Fin 7) (theta : ℝ) (ht : 0 ≤ theta)
    (hs : 4 ≤ sqDist (rad (x i)) (rad (x j)) (Real.cos theta)) :
    (angle (pairMin d b i j) : ℝ) ≤ theta := by
  have bi := box_bounds b x hx h0 i
  have bj := box_bounds b x hx h0 j
  have hmin (a c : ℤ) (ha : a = lo b i ∨ a = hi b i)
      (hc : c = lo b j ∨ c = hi b j) :
      pairMin d b i j ≤ D d a c := by
    rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have corner (a c : ℤ) (ha : a = lo b i ∨ a = hi b i)
      (hc : c = lo b j ∨ c = hi b j)
      (hsep : 4 ≤ sqDist (radius a : ℝ) (radius c : ℝ) (Real.cos theta)) :
      (angle (pairMin d b i j) : ℝ) ≤ theta := by
    have ha0 : 0 ≤ a := by rcases ha with rfl|rfl <;> exact le_max_left _ _
    have hc0 : 0 ≤ c := by rcases hc with rfl|rfl <;> exact le_max_left _ _
    have hv := validAngle_sound _ _ _ theta (pair_lookup d hd a c ha0 hc0) ht hsep
    apply le_trans _ hv
    rw [angle_cast,angle_cast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmin a c ha hc) scale_pos.le
  apply interval_angle _ _ _ _ _ _ theta _ bi.1 bi.2 bj.1 bj.2 hs
  · exact corner _ _ (Or.inl rfl) (Or.inl rfl)
  · exact corner _ _ (Or.inl rfl) (Or.inr rfl)
  · exact corner _ _ (Or.inr rfl) (Or.inl rfl)
  · exact corner _ _ (Or.inr rfl) (Or.inr rfl)

theorem chain_bound (h : HTable) (hh : ∀ e ∈ h, wallOK e)
    (ha : validAngle B B (angle alpha))
    (b : Box 7) (x : Fin 7 → ℝ) (hx : InBox b x)
    (h0 : ∀ i, 0 ≤ x i)
    (hu : ∀ i, rad (x i)^2 ≤ (B : ℝ)^2-4)
    (i j : Fin 7) (t : Fin 7 → ℝ) (hij : i ≠ j)
    (c : WallChain (rad (x i)) (rad (x j)) (arc t i j) (nSteps i j)) :
    ((H h (lo b i) : ℝ)+(H h (lo b j) : ℝ)+
      ((arcCount i j : ℝ)-1)*(alpha : ℝ)) / scale ≤ arc t i j := by
  have h1 := wall_angle _ _ _ _ (box_bounds b x hx h0 i).1 (hu i)
    c.first_nonneg c.first_sep (wall_lookup h hh _ (le_max_left _ _))
  have h2 := wall_angle _ _ _ _ (box_bounds b x hx h0 j).1 (hu j)
    c.last_nonneg c.last_sep (wall_lookup h hh _ (le_max_left _ _))
  have hm : (∑ _ : Fin (nSteps i j), (angle alpha : ℝ)) ≤ ∑ l, c.middle l :=
    Finset.sum_le_sum (fun l _ => validAngle_sound _ _ _ _ ha (c.middle_nonneg l) (c.middle_sep l))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  have hn : (nSteps i j : ℝ) = (arcCount i j : ℝ)-1 := by
    have hn' := nSteps_cast i j hij
    exact_mod_cast hn'
  rw [hn,angle_cast] at hm
  rw [angle_cast] at h1 h2
  have heq : ((H h (lo b i) : ℝ)+(H h (lo b j) : ℝ)+
      ((arcCount i j : ℝ)-1)*(alpha : ℝ))/scale =
      (H h (lo b i) : ℝ)/scale+(H h (lo b j) : ℝ)/scale+
      ((arcCount i j : ℝ)-1)*((alpha : ℝ)/scale) := by ring
  rw [heq]
  linarith [c.sum_le]

/-- Discharge the abstract weight bridge for every certified table subset. -/
theorem bridge (ha : validAngle B B (angle alpha)) : Bridge Feasible := by
  intro h d hh hd b x hx hp
  obtain ⟨hr,t,ht⟩ := hp
  refine ⟨fun i => scale*t i, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simp [weights]
  · obtain ⟨hgap,hsep,⟨c⟩⟩ := ht i j hij
    have hd' := pair_bound d hd b x hx (fun i => (hr i).1) i j _ hgap hsep
    rw [angle_cast] at hd'
    have hd'' := (div_le_iff₀ scale_pos).mp hd'
    have hc := chain_bound h hh ha b x hx (fun i => (hr i).1)
      (fun i => (hr i).2) i j t hij c
    have hc' := (div_le_iff₀ scale_pos).mp hc
    have hmax : ((max (pairMin d b i j)
        (H h (lo b i)+H h (lo b j)+(arcCount i j-1)*alpha) : ℤ) : ℝ)
        ≤ arc t i j * scale := by
      rcases le_total (pairMin d b i j)
        (H h (lo b i)+H h (lo b j)+(arcCount i j-1)*alpha) with hab|hba
      · rw [max_eq_right hab]
        push_cast
        exact hc'
      · rw [max_eq_left hba]
        exact hd''
    have htau : 2*Real.pi*scale ≤ (tau : ℝ) := by
      norm_num [scale,S,tau]
      linarith [Real.pi_lt_d20]
    unfold weights
    rw [if_neg hij]
    by_cases hw : j < i
    · rw [if_pos hw]
      push_cast at hmax ⊢
      rw [arc,if_pos hw] at hmax
      nlinarith
    · rw [if_neg hw]
      push_cast at hmax ⊢
      rw [arc,if_neg hw,add_zero] at hmax
      nlinarith

end CirclePacking21.Polar
