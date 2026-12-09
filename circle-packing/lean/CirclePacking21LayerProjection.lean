import CirclePacking21
import CirclePacking21NecessaryGeometry

/-! Global layer projection, exactly as in GLOBAL_EXACT.md §1.
Simultaneous projection and lifting are justified pairwise, not by
assuming that a search tree preserves an arbitrary contact pattern. -/
namespace CirclePacking21.LayerProjection

open CirclePacking21.Geometry
open LeapsInBounds LeapsInBounds.CircleInCircle

noncomputable def threshold (b : ℝ) : ℝ := b-4/b

noncomputable def project (b r : ℝ) : ℝ :=
  if threshold b ≤ r then b else r

noncomputable def lift (b B r : ℝ) : ℝ :=
  if threshold b ≤ r then B else r

theorem threshold_pos (b : ℝ) (hb : 2 < b) : 0 < threshold b := by
  unfold threshold
  have h : 4/b < b := (div_lt_iff₀ (by linarith : 0 < b)).2 (by nlinarith)
  linarith

theorem threshold_mul (b : ℝ) (hb : 0 < b) :
    b*threshold b = b^2-4 := by
  unfold threshold
  field_simp
  <;> ring

theorem threshold_mono {b B : ℝ} (hb : 0 < b) (h : b ≤ B) :
    threshold b ≤ threshold B := by
  have hB : 0 < B := hb.trans_le h
  have he : 4/B ≤ 4/b := by
    apply (div_le_div_iff₀ hB hb).2
    linarith
  unfold threshold
  linarith

theorem project_bounds (b r : ℝ) (hr : 0 ≤ r ∧ r ≤ b) :
    0 ≤ project b r ∧ project b r ≤ b := by
  unfold project
  split
  · exact ⟨hr.1.trans hr.2,le_rfl⟩
  · exact hr

/-- Project a single center, preserving every pair inequality. -/
theorem project_one (b r s c : ℝ) (hb : 2 < b)
    (hr : 0 ≤ r ∧ r ≤ b) (hs : 0 ≤ s ∧ s ≤ b)
    (hsep : 4 ≤ sqDist r s c) :
    4 ≤ sqDist (project b r) s c := by
  unfold project
  split
  next h =>
    have hp : 0 < r := (threshold_pos b hb).trans_le h
    have hq : b^2-4 ≤ b*r := by
      rw [← threshold_mul b (by linarith)]
      exact mul_le_mul_of_nonneg_left h (by linarith)
    have hs2 : s^2 ≤ b^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ b+s by linarith [hs.1])]
    unfold sqDist at hsep ⊢
    have hh := CirclePacking21.radial_projection b r s (s*c) hp hr.2 hs2 hq (by nlinarith)
    nlinarith
  next h => exact hsep

/-- Pairwise projection simultaneously produces a feasible packing. -/
theorem project_pair (b r s c : ℝ) (hb : 2 < b)
    (hr : 0 ≤ r ∧ r ≤ b) (hs : 0 ≤ s ∧ s ≤ b)
    (hsep : 4 ≤ sqDist r s c) :
    4 ≤ sqDist (project b r) (project b s) c := by
  have h := project_one b r s c hb hr hs hsep
  rw [sqDist_symm] at h
  have h' := project_one b s (project b r) c hb hs (project_bounds b r hr) h
  rwa [sqDist_symm] at h'

/-- Lift a wall radius, with all other radii still at most the old wall.
The dot product is bounded by the old wall radius. -/
theorem lift_one (b B s c : ℝ) (hb : 0 ≤ b) (hB : b ≤ B)
    (hs : 0 ≤ s ∧ s ≤ b) (hc : c ≤ 1)
    (hsep : 4 ≤ sqDist b s c) :
    4 ≤ sqDist B s c := by
  have ht : s*c ≤ b := by
    calc
      _ ≤ s*1 := mul_le_mul_of_nonneg_left hc hs.1
      _ = s := mul_one _
      _ ≤ b := hs.2
  unfold sqDist at hsep ⊢
  have h := CirclePacking21.boundary_lift B b s (s*c) hB ht (by nlinarith)
  nlinarith

theorem lift_pair (b B r s c : ℝ) (hb : 2 < b) (hB : b ≤ B)
    (hr : 0 ≤ r ∧ r ≤ b) (hs : 0 ≤ s ∧ s ≤ b)
    (hc : c ≤ 1) (hsep : 4 ≤ sqDist r s c) :
    4 ≤ sqDist (lift b B r) (lift b B s) c := by
  have hp := project_pair b r s c hb hr hs hsep
  by_cases h1 : threshold b ≤ r <;> by_cases h2 : threshold b ≤ s
  · simp only [project,h1,h2,if_true] at hp
    simp only [lift,h1,h2,if_true]
    have hratio : b^2 ≤ B^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ B+b by linarith)]
    have hn := mul_nonneg (sub_nonneg.mpr hratio) (sub_nonneg.mpr hc)
    unfold sqDist at hp ⊢
    nlinarith
  · simp only [project,h1,h2,if_true,if_false] at hp
    simp only [lift,h1,h2,if_true,if_false]
    exact lift_one b B s c (by linarith) hB hs hc hp
  · simp only [project,h1,h2,if_true,if_false] at hp
    simp only [lift,h1,h2,if_true,if_false]
    rw [sqDist_symm] at hp ⊢
    exact lift_one b B r c (by linarith) hB hr hc hp
  · simpa [lift,h1,h2] using hsep

theorem lift_bounds (b B r : ℝ) (hb : 2 < b) (hB : b ≤ B)
    (hr : 0 ≤ r ∧ r ≤ b) :
    0 ≤ lift b B r ∧ lift b B r ≤ B ∧
      (lift b B r = B ∨ lift b B r < threshold B) := by
  by_cases h : threshold b ≤ r
  · simp [lift,h,show 0 ≤ B by linarith]
  · have hlt := (lt_of_not_ge h).trans_le (threshold_mono (by linarith) hB)
    simp only [lift,h,if_false]
    exact ⟨hr.1,hr.2.trans hB,Or.inr hlt⟩

theorem q_eq : threshold (CirclePacking21.Table.B:ℝ) =
    (CirclePacking21.Table.q:ℝ) := by
  norm_num [threshold,CirclePacking21.Table.q,CirclePacking21.Table.B]

theorem q_cap : (CirclePacking21.Table.q:ℝ)^2 ≤
    (CirclePacking21.Table.B:ℝ)^2-4 := by
  norm_num [CirclePacking21.Table.q,CirclePacking21.Table.B]

theorem q_lt : (CirclePacking21.Table.q:ℝ) < (3312:ℝ)/1000 := by
  norm_num [CirclePacking21.Table.q,CirclePacking21.Table.B]

/-- The complete simultaneous geometric transformation, retaining the
angular labels, and remembering exactly which original centers were
projected. This is the initial reduction in the original proof. -/
theorem lifted_polar {n : ℕ} (b : ℝ) (r t : Fin n → ℝ)
    (hb : 2 < b) (hB : b ≤ (CirclePacking21.Table.B:ℝ))
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ b)
    (hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i))) :
    ∃ u : Fin n → ℝ,
      (∀ i, 0 ≤ u i ∧ u i ≤ (CirclePacking21.Table.B:ℝ)) ∧
      (∀ i, if threshold b ≤ r i then u i = (CirclePacking21.Table.B:ℝ)
        else u i = r i ∧ u i < (CirclePacking21.Table.q:ℝ)) ∧
      (∀ i j, i ≠ j → 4 ≤ sqDist (u i) (u j) (Real.cos (t j-t i))) := by
  refine ⟨fun i => lift b (CirclePacking21.Table.B:ℝ) (r i),?_,?_,?_⟩
  · intro i
    have h := lift_bounds b _ (r i) hb hB (hr i)
    exact ⟨h.1,h.2.1⟩
  · intro i
    by_cases h : threshold b ≤ r i
    · simp [lift,h]
    · have hlt := (lt_of_not_ge h).trans_le (threshold_mono (by linarith) hB)
      rw [q_eq] at hlt
      simp [lift,h,hlt]
  · intro i j hij
    exact lift_pair b _ _ _ _ hb hB (hr i) (hr j) (Real.cos_le_one _) (hsep i j hij)

#print axioms project_pair
#print axioms lift_pair
#print axioms lifted_polar

end CirclePacking21.LayerProjection
