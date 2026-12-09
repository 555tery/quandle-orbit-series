import CirclePacking21Profile
import CirclePacking21Propagation

/-! Geometry of the original existential origin replacement and
the exact pair-angle half_ok rejection. -/
namespace CirclePacking21.OriginalPruning

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.Table
open CirclePacking21.Polar

theorem zero_sep_left (s theta : ℝ) (hs : 2 ≤ s) :
    4 ≤ sqDist 0 s (Real.cos theta) := by
  unfold sqDist
  nlinarith [sq_nonneg (s-2)]

theorem zero_sep_right (r theta : ℝ) (hr : 2 ≤ r) :
    4 ≤ sqDist r 0 (Real.cos theta) := by
  rw [sqDist_symm]
  exact zero_sep_left r theta hr

theorem B_ge_two : (2:ℝ) ≤ (B:ℝ) := by norm_num [B]

/-- Replace any one core center by the origin, retaining its angular
label and the outer-chain witnesses. This is an existence-preserving
operation on the original cyclic class, not an exclusion. -/
theorem origin {n : ℕ} (C : Fin n → Fin n → ℕ)
    (x : Fin n → ℝ) (i : Fin n) (hx : Profile.Feasible C x)
    (hfar : ∀ j, j ≠ i → 2 ≤ rad (x j)) :
    Profile.Feasible C (Function.update x i 0) := by
  obtain ⟨hr,t,ht⟩ := hx
  have hz : rad (Function.update x i 0 i) = 0 := by simp [rad]
  have hy (j : Fin n) (hj : j ≠ i) : Function.update x i 0 j = x j := by
    simp [Function.update_of_ne hj]
  refine ⟨?_,t,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self,le_refl,true_and,rad,mul_zero,zero_pow (by decide : 2 ≠ 0)]
      nlinarith [B_ge_two]
    · simpa [hy j hj] using hr j
  · intro a b hab
    obtain ⟨hgap,hsep,hc⟩ := ht a b hab
    refine ⟨hgap,?_,?_⟩
    · by_cases ha : a = i
      · subst a
        have hb : b ≠ i := Ne.symm hab
        rw [hz,hy b hb]
        exact zero_sep_left _ _ (hfar b hb)
      · by_cases hb : b = i
        · subst b
          rw [hz,hy a ha]
          exact zero_sep_right _ _ (hfar a ha)
        · simpa [hy a ha,hy b hb] using hsep
    · intro hC
      obtain ⟨ch⟩ := hc hC
      refine ⟨⟨ch.first,ch.last,ch.middle,ch.first_nonneg,ch.last_nonneg,
        ch.middle_nonneg,?_,?_,ch.middle_sep,ch.sum_le⟩⟩
      · by_cases ha : a = i
        · subst a
          rw [hz]
          exact zero_sep_left _ _ B_ge_two
        · simpa [hy a ha] using ch.first_sep
      · by_cases hb : b = i
        · subst b
          rw [hz]
          exact zero_sep_left _ _ B_ge_two
        · simpa [hy b hb] using ch.last_sep

/-- Actual geometric premise for the original lo[j] >= pair_min test.
Coordinates are expressed in the common integer grid. -/
theorem origin_box {n : ℕ} (C : Fin n → Fin n → ℕ)
    (b : Box n) (i : Fin n) (p : ℤ)
    (hp : 2 ≤ rad (p:ℝ))
    (hlo : ∀ j, j ≠ i → p ≤ b.lo j)
    (hex : ∃ x, InBox b x ∧ Profile.Feasible C x) :
    ∃ x, InBox (Propagation.zeroBox b i) x ∧ Profile.Feasible C x := by
  apply Propagation.origin_existence _ b i _ hex
  intro x hx hf
  apply origin C x i hf
  intro j hj
  apply hp.trans
  unfold rad
  apply mul_le_mul_of_nonneg_left _ k_pos.le
  exact (show (p:ℝ) ≤ (b.lo j:ℝ) by exact_mod_cast hlo j hj).trans (hx j).1

/-- The pair angular rejection of half_ok, using a certified parent
closure and the four-corner table on the candidate child. -/
theorem half_pair_reject {n : ℕ} (C : Fin n → Fin n → ℕ)
    (d : DTable) (hd : ∀ e ∈ d, pairOK e)
    (child : Box n) (x t : Fin n → ℝ)
    (hx : InBox child x) (h0 : ∀ i, 0 ≤ x i)
    (i j : Fin n) (hgap : 0 ≤ Profile.arc t i j)
    (hcomp : 0 ≤ 2*Real.pi-Profile.arc t i j)
    (hsep : 4 ≤ sqDist (rad (x i)) (rad (x j)) (Real.cos (Profile.arc t i j)))
    (W : Weights n) (hW : Respects W (fun k => scale*t k))
    (hbad : Propagation.pairUpper W tau i j < Profile.pairMin d child i j) :
    False := by
  have hd1 := Profile.pair_bound d hd child x hx h0 i j _ hgap hsep
  have hc : Real.cos (2*Real.pi-Profile.arc t i j) = Real.cos (Profile.arc t i j) := by
    rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
    ring
  have hd2 := Profile.pair_bound d hd child x hx h0 i j _ hcomp (by rw [hc]; exact hsep)
  rw [angle_cast] at hd1 hd2
  have h1 := (div_le_iff₀ scale_pos).mp hd1
  have h2 := (div_le_iff₀ scale_pos).mp hd2
  have hT : (2*Real.pi)*scale ≤ (tau:ℝ) := by
    norm_num [scale,S,tau]
    linarith [Real.pi_lt_d20]
  have h := Propagation.pairUpper_sound W (fun k => scale*t k) hW tau
    (2*Real.pi*scale) hT i j (Profile.pairMin d child i j : ℝ)
    (by by_cases hw : j < i <;> simp [Profile.arc,hw] at h1 ⊢ <;> nlinarith)
    (by by_cases hw : j < i <;> simp [Profile.arc,hw] at h2 ⊢ <;> nlinarith)
  have hb : (Propagation.pairUpper W tau i j : ℝ) < (Profile.pairMin d child i j : ℝ) :=
    by exact_mod_cast hbad
  exact (not_lt_of_ge h) hb

#print axioms origin
#print axioms origin_box
#print axioms half_pair_reject

end CirclePacking21.OriginalPruning
