import CirclePacking21CoarseTable
import CirclePacking21ReplayRules

/-! The exact wall exclusion angle is a common geometric witness for
all ancestor and child boxes in the archived propagation trace. -/
namespace CirclePacking21.WallMinimum

open CirclePacking21.Global CirclePacking21.Geometry
open CirclePacking21.ReplayRules
open scoped BigOperators
set_option maxHeartbeats 0

local notation "B" => (CirclePacking21.Table.B : ℝ)

noncomputable def v (r : ℝ) : ℝ :=
  if r = 0 then 0 else Real.arccos (CirclePacking21.Angle.law r B)

theorem v_nonneg (r : ℝ) : 0 ≤ v r := by
  unfold v
  split
  · exact le_rfl
  · exact Real.arccos_nonneg _

theorem law_lower (r : ℝ) (hr : 0 < r) :
    -1 ≤ CirclePacking21.Angle.law r B := by
  unfold CirclePacking21.Angle.law
  have hb : (2:ℝ) ≤ B := by norm_num [CirclePacking21.Table.B]
  apply (le_div_iff₀ (by positivity : 0 < 2*r*B)).2
  nlinarith [sq_nonneg r,mul_nonneg hr.le (show 0 ≤ B by linarith)]

/-- Even when the required exclusion angle is zero, the separation
condition holds at the selected minimal angle. -/
theorem v_separated (r : ℝ) (hr : 0 ≤ r) :
    4 ≤ sqDist r B (Real.cos (v r)) := by
  by_cases hz : r = 0
  · subst r
    norm_num [v,sqDist,CirclePacking21.Table.B]
  · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
    have hb : 0 < B := by norm_num [CirclePacking21.Table.B]
    by_cases h : 1 ≤ CirclePacking21.Angle.law r B
    · have hl := (le_div_iff₀ (show 0 < 2*r*B by positivity)).mp h
      simp only [v,if_neg hz,Real.arccos_of_one_le h,Real.cos_zero,sqDist]
      unfold CirclePacking21.Angle.law at hl
      linarith
    · have hc := Real.cos_arccos (law_lower r hp) (le_of_not_ge h)
      simp only [v,if_neg hz,hc,sqDist]
      have hden : 2*r*B ≠ 0 := by positivity
      have he : 2*r*B*CirclePacking21.Angle.law r B = r^2+B^2-4 := by
        unfold CirclePacking21.Angle.law
        field_simp
      linarith

theorem v_le (r theta : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ theta)
    (hsep : 4 ≤ sqDist r B (Real.cos theta)) : v r ≤ theta := by
  by_cases hz : r = 0
  · simpa [v,hz] using ht
  · unfold v
    rw [if_neg hz]
    by_cases hpi : Real.pi ≤ theta
    · exact (Real.arccos_le_pi _).trans hpi
    · have hb : 0 < B := by norm_num [CirclePacking21.Table.B]
      have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      have hc : Real.cos theta ≤ CirclePacking21.Angle.law r B := by
        unfold CirclePacking21.Angle.law
        apply (le_div_iff₀ (show 0 < 2*r*B by positivity)).2
        unfold sqDist at hsep
        linarith
      exact (Real.arccos_le_arccos hc).trans_eq
        (Real.arccos_cos ht (le_of_not_ge hpi))

theorem table_le {n : ℕ} (N : ℕ) (h : CirclePacking21.Table.HTable)
    (hh : ∀ e ∈ h, CirclePacking21.CoarseTable.wallOK N e)
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x)
    (h0 : ∀ i, 0 ≤ x i) (i : Fin n)
    (hu : (CirclePacking21.CoarseTable.rad N (x i))^2 ≤ B^2-4) :
    (CirclePacking21.CoarseTable.H h (b.lo i):ℝ) ≤
      100000000*v (CirclePacking21.CoarseTable.rad N (x i)) := by
  have hr := mul_nonneg (CirclePacking21.CoarseTable.step_nonneg N) (h0 i)
  have ha := CirclePacking21.CoarseTable.wall_bound N h hh b x hx h0 i
    _ hu (v_nonneg _) (v_separated _ hr)
  rw [CirclePacking21.CoarseTable.ang_cast] at ha
  linarith

theorem table_le_of_valid {n : ℕ} (N : ℕ) (H' : ℤ → ℤ)
    (hh : ∀ i, CirclePacking21.Table.validAngle (CirclePacking21.CoarseTable.radius N (max 0 i))
      CirclePacking21.Table.B (CirclePacking21.CoarseTable.angle (H' i)))
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x)
    (h0 : ∀ i, 0 ≤ x i) (i : Fin n)
    (hu : (CirclePacking21.CoarseTable.rad N (x i))^2 ≤ B^2-4) :
    (H' (b.lo i):ℝ) ≤
      100000000*v (CirclePacking21.CoarseTable.rad N (x i)) := by
  have hr := mul_nonneg (CirclePacking21.CoarseTable.step_nonneg N) (h0 i)
  have ha := CirclePacking21.CoarseTable.wall_bound_of_valid N H' hh b x hx h0 i
    _ hu (v_nonneg _) (v_separated _ hr)
  rw [CirclePacking21.CoarseTable.ang_cast] at ha
  linarith

/-- A chain with C wall centers has C-1 consecutive wall-wall gaps.
It works for the whole revolution too, with both end radii equal. -/
theorem chain_min (r s theta : ℝ) (C : ℕ) (a : ℤ)
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : CirclePacking21.Table.validAngle CirclePacking21.Table.B CirclePacking21.Table.B
      (CirclePacking21.CoarseTable.angle a))
    (ch : CirclePacking21.Polar.WallChain r s theta (C-1)) :
    v r+v s+((C-1:ℕ):ℝ)*((a:ℝ)/100000000) ≤ theta := by
  have h₁ := v_le r ch.first hr ch.first_nonneg ch.first_sep
  have h₂ := v_le s ch.last hs ch.last_nonneg ch.last_sep
  have hm : (∑ _ : Fin (C-1), (CirclePacking21.CoarseTable.angle a:ℝ)) ≤
      ∑ i, ch.middle i :=
    Finset.sum_le_sum (fun i _ =>
      CirclePacking21.Table.validAngle_sound _ _ _ _ ha (ch.middle_nonneg i) (ch.middle_sep i))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
  rw [CirclePacking21.CoarseTable.ang_cast] at hm
  linarith [ch.sum_le]

/-- Scaled full-turn inequality of the original wall-cap rule. -/
theorem full_turn (r : ℝ) (m : ℕ) (a : ℤ)
    (hr : 0 ≤ r)
    (ha : CirclePacking21.Table.validAngle CirclePacking21.Table.B CirclePacking21.Table.B
      (CirclePacking21.CoarseTable.angle a))
    (ch : CirclePacking21.Polar.WallChain r r (2*Real.pi) (m-1)) :
    2*(100000000*v r)+((m-1:ℕ):ℝ)*(a:ℝ) ≤ 100000000*(2*Real.pi) := by
  have h := chain_min r r (2*Real.pi) m a hr hr ha ch
  linarith

#print axioms v_separated
#print axioms v_le
#print axioms table_le
#print axioms chain_min
#print axioms full_turn

end CirclePacking21.WallMinimum
