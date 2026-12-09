import CirclePacking21Global
import CirclePacking21Geometry
import CirclePacking21Trace

/-! Soundness of the original propagate_layers.py rules. The upper
bounds are retained from the parent box and remain valid for every
subset. The origin step is existential, unlike ordinary shaving. -/
namespace CirclePacking21.Propagation

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.Trace
open scoped BigOperators
set_option maxHeartbeats 0

/-- The exact *in-place* max-plus update used in solve.py and other_layers.py.
A single update preserves the feasible potentials, regardless of order. -/
def step {n : ℕ} (W : Weights n) (i j s : Fin n) : Weights n :=
  fun a b => if a = i ∧ b = j then max (W i j) (W i s+W s j) else W a b

theorem step_sound {n : ℕ} (W : Weights n) (t : Fin n → ℝ)
    (ht : Respects W t) (i j s : Fin n) :
    Respects (step W i j s) t := by
  intro a b
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := h
    simpa [step,relax] using relax_sound W t ht s i j
  · simpa [step,h] using ht a b

def updates {n : ℕ} (W : Weights n) : List (Fin n × Fin n × Fin n) → Weights n
  | [] => W
  | (i,j,s)::xs => updates (step W i j s) xs

theorem updates_sound {n : ℕ} (W : Weights n) (t : Fin n → ℝ)
    (ht : Respects W t) (xs : List (Fin n × Fin n × Fin n)) :
    Respects (updates W xs) t := by
  induction xs generalizing W with
  | nil => exact ht
  | cons a xs ih =>
    obtain ⟨i,j,s⟩ := a
    exact ih _ (step_sound W t ht i j s)

def wrap {n : ℕ} (i j : Fin n) (tau : ℤ) : ℤ :=
  if j < i then tau else 0

def upper {n : ℕ} (W : Weights n) (tau : ℤ) (i j : Fin n) : ℤ :=
  -W j i + wrap i j tau

def complementUpper {n : ℕ} (W : Weights n) (tau : ℤ) (i j : Fin n) : ℤ :=
  tau-W i j-wrap i j tau

def pairUpper {n : ℕ} (W : Weights n) (tau : ℤ) (i j : Fin n) : ℤ :=
  min (upper W tau i j) (complementUpper W tau i j)

/-- First oriented upper bound in the archived propagation code. -/
theorem upper_sound {n : ℕ} (W : Weights n) (t : Fin n → ℝ)
    (ht : Respects W t) (tau : ℤ) (T : ℝ) (hT : T ≤ tau)
    (i j : Fin n) :
    t j-t i+(if j < i then T else 0) ≤ (upper W tau i j : ℝ) := by
  have h := ht j i
  by_cases hw : j < i <;> simp [upper,wrap,hw] <;> push_cast <;> linarith

/-- Complementary arc upper bound, also valid for the same lower angle
of an unordered pair. -/
theorem complement_sound {n : ℕ} (W : Weights n) (t : Fin n → ℝ)
    (ht : Respects W t) (tau : ℤ) (T : ℝ) (hT : T ≤ tau)
    (i j : Fin n) :
    T-(t j-t i+(if j < i then T else 0)) ≤
      (complementUpper W tau i j : ℝ) := by
  have h := ht i j
  by_cases hw : j < i <;> simp [complementUpper,wrap,hw] <;> push_cast <;> linarith

theorem pairUpper_sound {n : ℕ} (W : Weights n) (t : Fin n → ℝ)
    (ht : Respects W t) (tau : ℤ) (T : ℝ) (hT : T ≤ tau)
    (i j : Fin n) (d : ℝ)
    (h₁ : d ≤ t j-t i+(if j < i then T else 0))
    (h₂ : d ≤ T-(t j-t i+(if j < i then T else 0))) :
    d ≤ (pairUpper W tau i j : ℝ) := by
  have hU := h₁.trans (upper_sound W t ht tau T hT i j)
  have hC := h₂.trans (complement_sound W t ht tau T hT i j)
  unfold pairUpper
  rcases le_total (upper W tau i j) (complementUpper W tau i j) with h | h
  · rw [min_eq_left h]
    exact hU
  · rw [min_eq_right h]
    exact hC

/-- hu starts at floor((tau-(m-1)*alpha)/2), then is tightened by
upper[i,j]-(C-1)*alpha-H[lo[j]]. These inequalities are used only as
integer rejection tests, not as rounded real upper bounds. -/
theorem fullTurn_reject (h alpha tau : ℤ) (m : ℕ) (v T : ℝ)
    (hv : (h:ℝ) ≤ v) (hT : T ≤ tau)
    (hchain : 2*v+((m-1:ℕ):ℝ)*(alpha:ℝ) ≤ T)
    (hbad : tau < 2*h+((m-1:ℕ):ℤ)*alpha) : False := by
  have hb : (tau:ℝ) < 2*(h:ℝ)+((m-1:ℕ):ℝ)*(alpha:ℝ) := by exact_mod_cast hbad
  linarith

theorem floorWall_reject (h alpha tau : ℤ) (m : ℕ) (v T : ℝ)
    (hv : (h:ℝ) ≤ v) (hT : T ≤ tau)
    (hchain : 2*v+((m-1:ℕ):ℝ)*(alpha:ℝ) ≤ T)
    (hbad : (tau-((m-1:ℕ):ℤ)*alpha)/2 < h) : False := by
  apply fullTurn_reject h alpha tau m v T hv hT hchain
  omega

theorem chainWall_reject (h hother alpha up : ℤ) (C : ℕ)
    (v w arc : ℝ)
    (hv : (h:ℝ) ≤ v) (hw : (hother:ℝ) ≤ w)
    (hchain : v+w+((C-1:ℕ):ℝ)*(alpha:ℝ) ≤ arc)
    (hu : arc ≤ up)
    (hbad : up-((C-1:ℕ):ℤ)*alpha-hother < h) : False := by
  have hb : (up:ℝ)-((C-1:ℕ):ℝ)*(alpha:ℝ)-(hother:ℝ) < (h:ℝ) := by
    exact_mod_cast hbad
  linarith

/-- pair_min is ceil(2/gridstep). Strict integer comparison of the
upper endpoints is safe; lower propagation must use pair_min-1. -/
theorem triangle_reject (ri rj p u v : ℝ)
    (hpair : p ≤ ri+rj) (hi : ri ≤ u) (hj : rj ≤ v)
    (hbad : u+v < p) : False := by linarith

theorem integer_triangle_reject (ri rj threshold : ℝ) (p u v : ℤ)
    (hp : ((p-1:ℤ):ℝ) < threshold)
    (hpair : threshold ≤ ri+rj) (hi : ri ≤ u) (hj : rj ≤ v)
    (hbad : u+v < p) : False := by
  have h : u+v ≤ p-1 := by omega
  have h' : (u:ℝ)+(v:ℝ) ≤ ((p-1:ℤ):ℝ) := by exact_mod_cast h
  linarith

theorem prefixMoment_reject {n : ℕ} (r : Fin n → ℝ) (u : Fin n → ℤ)
    (threshold : ℝ) (p : ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ (u i : ℝ))
    (hm : threshold ≤ ∑ i, (r i)^2)
    (hp : ((p-1:ℤ):ℝ) < threshold)
    (hbad : (∑ i, (u i)^2) < p) : False := by
  have hsum : (∑ i, (r i)^2) ≤ ∑ i, (u i:ℝ)^2 := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨h0,hu⟩ := hr i
    have hu0 : 0 ≤ (u i:ℝ) := h0.trans hu
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hu0 h0)]
  have hi : (∑ i, (u i)^2) ≤ p-1 := by omega
  have hi' : (∑ i, (u i:ℝ)^2) ≤ ((p-1:ℤ):ℝ) := by exact_mod_cast hi
  linarith

/-- The archived prefix-radius test has the same directed rounding. -/
theorem prefixRadius_reject (r bound : ℝ) (p u : ℤ)
    (hbound : bound ≤ r) (hu : r ≤ u)
    (hp : ((p-1:ℤ):ℝ) < bound) (hbad : u < p) : False := by
  have h : u ≤ p-1 := by omega
  have h' : (u:ℝ) ≤ ((p-1:ℤ):ℝ) := by exact_mod_cast h
  linarith

/-- Excluding a lower or upper closed half preserves the remaining
coverage. Bisection search for a stronger cut needs no monotonicity
claim: only the final discarded interval must be certified. -/
theorem shave_lower {n : ℕ} (P : (Fin n → ℝ) → Prop)
    (b : Box n) (i : Fin n) (cut : ℤ)
    (h : ∀ x, InBox (leftBox b i cut) x → P x → False) :
    ∀ x, InBox b x → P x → InBox (rightBox b i cut) x := by
  intro x hx hp
  rcases le_total (x i) (cut:ℝ) with hl | hu
  · exact False.elim (h x (leftBox_cover b x i cut hx hl) hp)
  · exact rightBox_cover b x i cut hx hu

theorem shave_upper {n : ℕ} (P : (Fin n → ℝ) → Prop)
    (b : Box n) (i : Fin n) (cut : ℤ)
    (h : ∀ x, InBox (rightBox b i cut) x → P x → False) :
    ∀ x, InBox b x → P x → InBox (leftBox b i cut) x := by
  intro x hx hp
  rcases le_total (x i) (cut:ℝ) with hl | hu
  · exact leftBox_cover b x i cut hx hl
  · exact False.elim (h x (rightBox_cover b x i cut hx hu) hp)

def zeroBox {n : ℕ} (b : Box n) (i : Fin n) : Box n :=
  ⟨Function.update b.lo i 0,Function.update b.hi i 0⟩

theorem zeroBox_sound {n : ℕ} (b : Box n) (x : Fin n → ℝ)
    (i : Fin n) (hx : InBox b x) :
    InBox (zeroBox b i) (Function.update x i 0) := by
  intro j
  by_cases h : j = i
  · subst j
    simp [zeroBox]
  · simpa [zeroBox,Function.update_of_ne h] using hx j

/-- Origin replacement preserves existence, not the old radial vector.
The geometry premise is to be discharged by the actual polar packing
lemma, including the free angular label at the origin. -/
theorem origin_existence {n : ℕ} (P : (Fin n → ℝ) → Prop)
    (b : Box n) (i : Fin n)
    (h : ∀ x, InBox b x → P x → P (Function.update x i 0))
    (hex : ∃ x, InBox b x ∧ P x) :
    ∃ x, InBox (zeroBox b i) x ∧ P x := by
  obtain ⟨x,hx,hp⟩ := hex
  exact ⟨_,zeroBox_sound b x i hx,h x hx hp⟩

#print axioms updates_sound
#print axioms pairUpper_sound
#print axioms floorWall_reject
#print axioms prefixMoment_reject
#print axioms shave_lower
#print axioms origin_existence

end CirclePacking21.Propagation
