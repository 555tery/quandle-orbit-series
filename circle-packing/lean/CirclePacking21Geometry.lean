import CirclePacking21Global
import CirclePacking21Angle

/-! Soundness of the actual corner/arc arithmetic used in
solve.py, propagate_layers.py and upper_cover/localize.py.
Unlike the ratio form, the distance polynomial also covers zero radii.
-/
namespace CirclePacking21.Geometry

open CirclePacking21.Global

noncomputable def sqDist (r s c : ℝ) : ℝ :=
  r^2+s^2-2*r*s*c

/-- A monic quadratic has no strict interior maximum on a closed interval. -/
theorem quadratic_endpoint (l x u a b : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    x^2+a*x+b ≤ max (l^2+a*l+b) (u^2+a*u+b) := by
  by_cases h : 0 ≤ u+x+a
  · have hp := mul_nonneg (sub_nonneg.mpr hu) h
    apply le_trans (show x^2+a*x+b ≤ u^2+a*u+b by nlinarith)
    exact le_max_right _ _
  · have hlx : l+x+a ≤ 0 := by linarith
    have hp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hlx
    apply le_trans (show x^2+a*x+b ≤ l^2+a*l+b by nlinarith)
    exact le_max_left _ _

theorem sqDist_symm (r s c : ℝ) : sqDist r s c = sqDist s r c := by
  unfold sqDist
  ring

theorem sqDist_endpoint (l r u s c : ℝ) (hl : l ≤ r) (hu : r ≤ u) :
    sqDist r s c ≤ max (sqDist l s c) (sqDist u s c) := by
  have h := quadratic_endpoint l r u (-2*s*c) (s^2) hl hu
  unfold sqDist
  have h₁ (x : ℝ) : x^2+(-2*s*c)*x+s^2 = x^2+s^2-2*x*s*c := by ring
  simpa only [h₁] using h

/-- At the same angle, a rectangle of radial coordinates has a distance
maximum at one of its four corners. No nonzero-radius assumption. -/
theorem distance_four_corners (l r u a s b c : ℝ)
    (hl : l ≤ r) (hu : r ≤ u) (ha : a ≤ s) (hb : s ≤ b) :
    sqDist r s c ≤ max (max (sqDist l a c) (sqDist l b c))
                        (max (sqDist u a c) (sqDist u b c)) := by
  apply le_trans (sqDist_endpoint l r u s c hl hu)
  apply max_le
  · have h := sqDist_endpoint a s b l c ha hb
    rw [sqDist_symm s l, sqDist_symm a l, sqDist_symm b l] at h
    exact le_trans h (le_max_left _ _)
  · have h := sqDist_endpoint a s b u c ha hb
    rw [sqDist_symm s u, sqDist_symm a u, sqDist_symm b u] at h
    exact le_trans h (le_max_right _ _)

/-- Soundness for one table entry. The three branches correspond to:
zero angle bound; impossible radial pair; positive radii with an
exactly certified cosine lower bound. -/
theorem corner_certificate (r s a theta : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ theta)
    (hsep : 4 ≤ sqDist r s (Real.cos theta))
    (hcert : a = 0 ∨ r+s < 2 ∨
      (0 < r ∧ 0 < s ∧ a ≤ Real.pi ∧
        r^2+s^2-4 ≤ 2*r*s*Real.cos a)) :
    a ≤ theta := by
  rcases hcert with hzero | himp | ⟨hrp,hsp,hapi,hcos⟩
  · simpa [hzero] using ht
  · have hprod := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num)
      (mul_nonneg hr hs)) (show 0 ≤ 1 + Real.cos theta by
        linarith [Real.neg_one_le_cos theta])
    have hupper : sqDist r s (Real.cos theta) ≤ (r+s)^2 := by
      unfold sqDist
      nlinarith
    have hsmall := mul_pos (show 0 < 2-(r+s) by linarith)
      (show 0 < 2+(r+s) by linarith)
    exfalso
    nlinarith
  · by_contra! h
    have hstrict := Real.cos_lt_cos_of_nonneg_of_le_pi ht hapi h
    have hp := mul_pos (show 0 < 2*r*s by positivity)
      (sub_pos.mpr hstrict)
    unfold sqDist at hsep
    nlinarith

/-- A verified lower angular bound for all four corners is also valid
for every feasible point inside the radial rectangle. Infeasible
corners may have arbitrary table values. -/
theorem interval_angle (l r u a s b theta d : ℝ)
    (hl : l ≤ r) (hu : r ≤ u) (ha : a ≤ s) (hb : s ≤ b)
    (hsep : 4 ≤ sqDist r s (Real.cos theta))
    (hll : 4 ≤ sqDist l a (Real.cos theta) → d ≤ theta)
    (hlu : 4 ≤ sqDist l b (Real.cos theta) → d ≤ theta)
    (hul : 4 ≤ sqDist u a (Real.cos theta) → d ≤ theta)
    (huu : 4 ≤ sqDist u b (Real.cos theta) → d ≤ theta) :
    d ≤ theta := by
  have h := le_trans hsep (distance_four_corners l r u a s b (Real.cos theta)
    hl hu ha hb)
  rcases le_total (max (sqDist l a (Real.cos theta)) (sqDist l b (Real.cos theta)))
    (max (sqDist u a (Real.cos theta)) (sqDist u b (Real.cos theta))) with h₁ | h₁
  · rw [max_eq_right h₁] at h
    rcases le_total (sqDist u a (Real.cos theta)) (sqDist u b (Real.cos theta)) with h₂ | h₂
    · rw [max_eq_right h₂] at h
      exact huu h
    · rw [max_eq_left h₂] at h
      exact hul h
  · rw [max_eq_left h₁] at h
    rcases le_total (sqDist l a (Real.cos theta)) (sqDist l b (Real.cos theta)) with h₂ | h₂
    · rw [max_eq_right h₂] at h
      exact hlu h
    · rw [max_eq_left h₂] at h
      exact hll h

/-- Arc with C outer centers: integer lower bound in angular units.
Nat subtraction is harmless since the zero-count branch is separate. -/
def arcLower (d h₁ h₂ alpha : ℤ) (C : ℕ) : ℤ :=
  if C = 0 then d else max d (h₁+h₂+((C-1 : ℕ) : ℤ)*alpha)

def arcWeight (d h₁ h₂ alpha tau : ℤ) (C : ℕ) (wrap : Bool) : ℤ :=
  arcLower d h₁ h₂ alpha C - (if wrap then tau else 0)

/-- The max-plus input edge in matrix() is a necessary potential
difference, once the geometric inner-pair and wall-chain inequalities
are proved. The wrap uses an upper bound for a full turn. -/
theorem arcWeight_sound (d h₁ h₂ alpha tau : ℤ) (C : ℕ) (wrap : Bool)
    (ti tj turn : ℝ)
    (htau : turn ≤ (tau : ℝ))
    (hd : (d : ℝ) ≤ tj-ti+(if wrap then turn else 0))
    (hc : C ≠ 0 → (h₁ : ℝ)+(h₂ : ℝ)+((C-1 : ℕ) : ℝ)*(alpha : ℝ)
      ≤ tj-ti+(if wrap then turn else 0)) :
    (arcWeight d h₁ h₂ alpha tau C wrap : ℝ) ≤ tj-ti := by
  have ha : (arcLower d h₁ h₂ alpha C : ℝ) ≤
      tj-ti+(if wrap then turn else 0) := by
    by_cases hz : C = 0
    · simpa [arcLower,hz] using hd
    · have h := hc hz
      have hh : ((h₁+h₂+((C-1 : ℕ) : ℤ)*alpha : ℤ) : ℝ) ≤
          tj-ti+(if wrap then turn else 0) := by
        push_cast
        exact h
      unfold arcLower
      rw [if_neg hz]
      rcases le_total d (h₁+h₂+((C-1 : ℕ) : ℤ)*alpha) with he | he
      · rw [max_eq_right he]
        exact hh
      · rw [max_eq_left he]
        exact hd
  cases wrap <;> simp [arcWeight] at ha ⊢ <;> linarith

/-- A radial shaving bound with the exact rounding direction used
by pair_min - 1 - hi[j] in the archived search. -/
theorem triangle_shave (r s : ℝ) (p hi : ℤ)
    (hp : ((p-1 : ℤ) : ℝ) ≤ r+s) (hs : s ≤ (hi : ℝ)) :
    ((p-1-hi : ℤ) : ℝ) ≤ r := by
  push_cast at hp ⊢
  linarith

end CirclePacking21.Geometry
