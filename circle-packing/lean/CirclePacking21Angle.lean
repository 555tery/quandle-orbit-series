import Mathlib

/-! Exact real-algebraic bounds used to justify corner entries of the
radial interval tables. Zero-radius and impossible-pair cases are separate
obligations and are not assumed in these positive-radius statements. -/

namespace CirclePacking21.Angle

/-- Difference of the ratio form of the cosine-law expression. -/
theorem ratio_difference (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((b + c/b) - (a + c/a)) * (a*b) = (b-a)*(a*b-c) := by
  field_simp
  <;> ring

theorem ratio_le_of_mul_ge (a b c : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hc : c ≤ a*b) :
    a+c/a ≤ b+c/b := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h := ratio_difference a b c ha.ne' hb.ne'
  have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hc)
  have habp := mul_pos ha hb
  by_contra! hn
  have hm := mul_neg_of_neg_of_pos (sub_neg.mpr hn) habp
  linarith

theorem ratio_ge_of_mul_le (a b c : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hc : a*b ≤ c) :
    b+c/b ≤ a+c/a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h := ratio_difference a b c ha.ne' hb.ne'
  have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) (sub_nonpos.mpr hc)
  have habp := mul_pos ha hb
  by_contra! hn
  have hm := mul_pos (sub_pos.mpr hn) habp
  linarith

/-- No interior maximum for r+c/r on a positive closed interval.
This holds for every sign of c. -/
theorem ratio_endpoint (l r u c : ℝ)
    (hl : 0 < l) (hlr : l ≤ r) (hru : r ≤ u) :
    r+c/r ≤ max (l+c/l) (u+c/u) := by
  have hr := lt_of_lt_of_le hl hlr
  by_cases h : c ≤ r*u
  · exact le_trans (ratio_le_of_mul_ge r u c hr hru h) (le_max_right _ _)
  · have hprod : l*r ≤ r*u := by
      have := mul_le_mul_of_nonneg_right (le_trans hlr hru) hr.le
      nlinarith
    exact le_trans
      (ratio_ge_of_mul_le l r c hl hlr (le_trans hprod (le_of_not_ge h)))
      (le_max_left _ _)

noncomputable def law (r s : ℝ) : ℝ := (r^2+s^2-4)/(2*r*s)

theorem law_symm (r s : ℝ) : law r s = law s r := by
  unfold law
  congr 1 <;> ring

theorem law_ratio (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    law r s = (r + (s^2-4)/r)/(2*s) := by
  unfold law
  field_simp
  <;> ring

theorem law_endpoint (l r u s : ℝ)
    (hl : 0 < l) (hlr : l ≤ r) (hru : r ≤ u) (hs : 0 < s) :
    law r s ≤ max (law l s) (law u s) := by
  have hr := lt_of_lt_of_le hl hlr
  have hu := lt_of_lt_of_le hr hru
  have h := ratio_endpoint l r u (s^2-4) hl hlr hru
  rw [law_ratio r s hr hs, law_ratio l s hl hs, law_ratio u s hu hs]
  rcases le_total (l+(s^2-4)/l) (u+(s^2-4)/u) with hle | hge
  · rw [max_eq_right hle] at h
    exact le_trans (div_le_div_of_nonneg_right h (by positivity)) (le_max_right _ _)
  · rw [max_eq_left hge] at h
    exact le_trans (div_le_div_of_nonneg_right h (by positivity)) (le_max_left _ _)

/-- The two-dimensional cosine-law maximum is attained at a corner
of a positive radial rectangle. This is the mathematical justification
for the four-corner lower angular table in the original search. -/
theorem law_four_corners (l r u a s b : ℝ)
    (hl : 0 < l) (hlr : l ≤ r) (hru : r ≤ u)
    (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) :
    law r s ≤ max (max (law l a) (law l b)) (max (law u a) (law u b)) := by
  have hs := lt_of_lt_of_le ha has
  have hu := lt_of_lt_of_le hl (le_trans hlr hru)
  apply le_trans (law_endpoint l r u s hl hlr hru hs)
  apply max_le
  · have h := law_endpoint a s b l ha has hsb hl
    rw [law_symm s l, law_symm a l, law_symm b l] at h
    exact le_trans h (le_max_left _ _)
  · have h := law_endpoint a s b u ha has hsb hu
    rw [law_symm s u, law_symm a u, law_symm b u] at h
    exact le_trans h (le_max_right _ _)

/-- The wall exclusion angle is nondecreasing in core radius in the
range r*s ≤ B²-4 (expressed first as a nonincreasing cosine). -/
theorem wall_cos_antitone (B r s : ℝ) (hB : 0 < B)
    (hr : 0 < r) (hrs : r ≤ s) (h : r*s ≤ B^2-4) :
    law s B ≤ law r B := by
  have hs := lt_of_lt_of_le hr hrs
  rw [law_ratio s B hs hB, law_ratio r B hr hB]
  exact div_le_div_of_nonneg_right
    (ratio_ge_of_mul_le r s (B^2-4) hr hrs h) (by positivity)

/-- A rationally certified lower angle is a valid real lower bound
whenever its cosine is at least the upper cosine constraint. -/
theorem angle_lower_of_cos (t theta c : ℝ)
    (hth : 0 ≤ theta) (ht : t ≤ Real.pi)
    (hcos : Real.cos theta ≤ c) (hcert : c ≤ Real.cos t) :
    t ≤ theta := by
  by_contra! h
  have hstrict := Real.cos_lt_cos_of_nonneg_of_le_pi hth ht h
  linarith

end CirclePacking21.Angle
