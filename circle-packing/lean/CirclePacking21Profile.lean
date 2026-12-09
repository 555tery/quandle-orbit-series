import CirclePacking21Polar
import CirclePacking21TablePilot

/-! Necessary angular constraints for arbitrary layer profiles, not only
the final seven-core word. Coarse and fine grids can be represented on
the same integer grid by multiplying indices by the appropriate power
of two, and angular weights by powers of ten. -/
namespace CirclePacking21.Profile

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.Table
open CirclePacking21.Polar
open scoped BigOperators
set_option maxHeartbeats 0

def lo {n : ℕ} (b : Box n) (i : Fin n) : ℤ := max 0 (b.lo i)
def hi {n : ℕ} (b : Box n) (i : Fin n) : ℤ := max 0 (b.hi i)

def pairMin {n : ℕ} (d : DTable) (b : Box n) (i j : Fin n) : ℤ :=
  min (min (D d (lo b i) (lo b j)) (D d (lo b i) (hi b j)))
      (min (D d (hi b i) (lo b j)) (D d (hi b i) (hi b j)))

noncomputable def arc {n : ℕ} (t : Fin n → ℝ) (i j : Fin n) : ℝ :=
  t j - t i + (if j < i then 2*Real.pi else 0)

def weights {n : ℕ} (C : Fin n → Fin n → ℕ)
    (h : HTable) (d : DTable) (b : Box n) : Weights n :=
  fun i j => if i = j then 0 else
    arcWeight (pairMin d b i j) (H h (lo b i)) (H h (lo b j)) alpha tau
      (C i j) (decide (j < i))

/-- The count C of wall centers on each arc is supplied by the cyclic
composition. Zero-wall arcs require only the core-pair constraint. -/
def Feasible {n : ℕ} (C : Fin n → Fin n → ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ rad (x i)^2 ≤ (B : ℝ)^2-4) ∧
  ∃ t : Fin n → ℝ, ∀ i j, i ≠ j →
    0 ≤ arc t i j ∧
    4 ≤ sqDist (rad (x i)) (rad (x j)) (Real.cos (arc t i j)) ∧
    (C i j ≠ 0 →
      Nonempty (WallChain (rad (x i)) (rad (x j)) (arc t i j) (C i j-1)))

theorem box_bounds {n : ℕ} (b : Box n) (x : Fin n → ℝ) (hx : InBox b x)
    (h0 : ∀ i, 0 ≤ x i) (i : Fin n) :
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

theorem pair_bound {n : ℕ} (d : DTable) (hd : ∀ e ∈ d, pairOK e)
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x) (h0 : ∀ i, 0 ≤ x i)
    (i j : Fin n) (theta : ℝ) (ht : 0 ≤ theta)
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


theorem chain_bound {n : ℕ} (h : HTable) (hh : ∀ e ∈ h, wallOK e)
    (ha : validAngle B B (angle alpha))
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x)
    (h0 : ∀ i, 0 ≤ x i)
    (hu : ∀ i, rad (x i)^2 ≤ (B : ℝ)^2-4)
    (i j : Fin n) (t : Fin n → ℝ) (C : ℕ)
    (c : WallChain (rad (x i)) (rad (x j)) (arc t i j) (C-1)) :
    ((H h (lo b i) : ℝ)+(H h (lo b j) : ℝ)+
      ((C-1 : ℕ) : ℝ)*(alpha : ℝ)) / scale ≤ arc t i j := by
  have h1 := wall_angle _ _ _ _ (box_bounds b x hx h0 i).1 (hu i)
    c.first_nonneg c.first_sep (wall_lookup h hh _ (le_max_left _ _))
  have h2 := wall_angle _ _ _ _ (box_bounds b x hx h0 j).1 (hu j)
    c.last_nonneg c.last_sep (wall_lookup h hh _ (le_max_left _ _))
  have hm : (∑ _ : Fin (C-1), (angle alpha : ℝ)) ≤ ∑ l, c.middle l :=
    Finset.sum_le_sum (fun l _ => validAngle_sound _ _ _ _ ha (c.middle_nonneg l) (c.middle_sep l))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  rw [angle_cast] at hm h1 h2
  have heq : ((H h (lo b i) : ℝ)+(H h (lo b j) : ℝ)+
      ((C-1 : ℕ) : ℝ)*(alpha : ℝ))/scale =
      (H h (lo b i) : ℝ)/scale+(H h (lo b j) : ℝ)/scale+
      ((C-1 : ℕ) : ℝ)*((alpha : ℝ)/scale) := by ring
  rw [heq]
  linarith [c.sum_le]

theorem bridge {n : ℕ} (C : Fin n → Fin n → ℕ)
    (h : HTable) (d : DTable) (hh : ∀ e ∈ h, wallOK e)
    (hd : ∀ e ∈ d, pairOK e)
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x) (hp : Feasible C x) :
    ∃ t : Fin n → ℝ, Respects (weights C h d b) t := by
  obtain ⟨hr,t,ht⟩ := hp
  refine ⟨fun i => scale*t i, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simp [weights]
  · obtain ⟨hgap,hsep,hchain⟩ := ht i j hij
    have hpair := pair_bound d hd b x hx (fun k => (hr k).1) i j _ hgap hsep
    rw [angle_cast] at hpair
    have hpair' := (div_le_iff₀ scale_pos).mp hpair
    have hchain' (hc : C i j ≠ 0) :
        (H h (lo b i) : ℝ)+(H h (lo b j) : ℝ)+
          ((C i j-1 : ℕ) : ℝ)*(alpha : ℝ) ≤ arc t i j*scale := by
      obtain ⟨ch⟩ := hchain hc
      exact (div_le_iff₀ scale_pos).mp
        (chain_bound h hh TablePilot.alpha_check b x hx (fun k => (hr k).1)
          (fun k => (hr k).2) i j t (C i j) ch)
    have hturn : 2*Real.pi*scale ≤ (tau : ℝ) := by
      norm_num [scale,S,tau]
      linarith [Real.pi_lt_d20]
    simp only [weights,if_neg hij]
    apply arcWeight_sound (pairMin d b i j) (H h (lo b i)) (H h (lo b j))
      alpha tau (C i j) (decide (j < i)) (scale*t i) (scale*t j)
      (2*Real.pi*scale) hturn
    · by_cases hw : j < i
      · simp [arc,hw] at hpair' ⊢
        nlinarith
      · simp [arc,hw] at hpair' ⊢
        nlinarith
    · intro hc
      have hc' := hchain' hc
      by_cases hw : j < i
      · simp [arc,hw] at hc' ⊢
        nlinarith
      · simp [arc,hw] at hc' ⊢
        nlinarith

/-- The certified alpha lower bound excludes fourteen or more wall disks.
Only the ordinary circular consecutive gaps and their full-turn sum
are needed. -/
theorem outer_count (m : ℕ) (g : Fin m → ℝ)
    (hg : ∀ i, 0 ≤ g i)
    (hs : ∀ i, 4 ≤ sqDist (B : ℝ) (B : ℝ) (Real.cos (g i)))
    (ht : (∑ i, g i) ≤ 2*Real.pi) : m ≤ 13 := by
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    validAngle_sound B B (angle alpha) (g i) TablePilot.alpha_check (hg i) (hs i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have h' : (m : ℝ)*((4747784708900813 : ℝ)/10000000000000000) ≤ 2*Real.pi := by
    norm_num [angle,alpha,S] at h
    exact h.trans ht
  by_contra! hm
  have hm' : (14:ℝ) ≤ m := by exact_mod_cast hm
  linarith [Real.pi_lt_d20]

/-- A core-pair radial triangle test, including zero radii. -/
theorem pair_radius_sum (r s theta : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : 4 ≤ sqDist r s (Real.cos theta)) : 2 ≤ r+s := by
  have hp := mul_nonneg (mul_nonneg hr hs)
    (show 0 ≤ 1+Real.cos theta by linarith [Real.neg_one_le_cos theta])
  have hh : 4 ≤ (r+s)^2 := by unfold sqDist at h; nlinarith
  by_contra! hn
  have hneg := mul_pos (show 0 < 2-r-s by linarith)
    (show 0 < 2+r+s by linarith)
  nlinarith

#print axioms bridge
#print axioms outer_count
#print axioms pair_radius_sum

end CirclePacking21.Profile
