import Mathlib
import LeapsInBounds.Proofs.CircleInCircleBasic

/-!
Initial proof development for 21 unit disks. The authoritative packing
predicate is imported from Leaps in Bounds, not redefined here.
The global cover and numerical local certificate are not yet proved.
-/

open scoped BigOperators
open LeapsInBounds
open LeapsInBounds.CircleInCircle

namespace CirclePacking21

set_option autoImplicit false

/-- Algebraic core of the radial projection in GLOBAL_EXACT.md, §1.
Here t is the other center's component in the radial unit direction. -/
theorem radial_projection
    (b r s t : ℝ) (hr : 0 < r) (hrb : r ≤ b)
    (hs : s ^ 2 ≤ b ^ 2) (hq : b ^ 2 - 4 ≤ b * r)
    (hsep : 4 ≤ r ^ 2 + s ^ 2 - 2 * r * t) :
    4 ≤ b ^ 2 + s ^ 2 - 2 * b * t := by
  have hprod : 0 ≤ r * (b + r - 2 * t) := by nlinarith
  have hfactor : 0 ≤ b + r - 2 * t := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hr hn
    linarith
  have hgain := mul_nonneg (sub_nonneg.mpr hrb) hfactor
  nlinarith

/-- Lift a wall center to a larger radius, with the other center fixed. -/
theorem boundary_lift
    (B b s t : ℝ) (hB : b ≤ B) (ht : t ≤ b)
    (hsep : 4 ≤ b ^ 2 + s ^ 2 - 2 * b * t) :
    4 ≤ B ^ 2 + s ^ 2 - 2 * B * t := by
  have hfactor : 0 ≤ B + b - 2 * t := by linarith
  have hgain := mul_nonneg (sub_nonneg.mpr hB) hfactor
  nlinarith

/-- Replacing a selected center by zero preserves its separation from
every other center of radial distance at least 2. -/
theorem origin_replacement (x y : ℝ) (h : 4 ≤ x ^ 2 + y ^ 2) :
    4 ≤ (0 - x) ^ 2 + (0 - y) ^ 2 := by nlinarith

/-- Weight of a rational directed walk, including each edge exactly once. -/
def pathWeight {V : Type} (w : V → V → ℚ) (a : V) : List V → ℚ
  | [] => 0
  | v :: vs => w a v + pathWeight w v vs

def pathEnd {V : Type} (a : V) : List V → V
  | [] => a
  | v :: vs => pathEnd v vs

/-- A rational lower-bound path implies a real difference inequality. -/
theorem pathWeight_le {V : Type} (w : V → V → ℚ) (theta : V → ℝ)
    (h : ∀ i j, (w i j : ℝ) ≤ theta j - theta i)
    (a : V) (vs : List V) :
    (pathWeight w a vs : ℝ) ≤ theta (pathEnd a vs) - theta a := by
  induction vs generalizing a with
  | nil => simp [pathWeight, pathEnd]
  | cons v vs ih =>
    simp only [pathWeight, pathEnd, Rat.cast_add]
    have h₁ := h a v
    have h₂ := ih v
    linarith

/-- A positive rational cycle excludes every real potential. This is the
soundness direction required by max-plus angular pruning. -/
theorem positive_cycle_excludes {V : Type} (w : V → V → ℚ)
    (a : V) (vs : List V) (hc : pathEnd a vs = a)
    (hp : 0 < pathWeight w a vs) :
    ¬ ∃ theta : V → ℝ, ∀ i j, (w i j : ℝ) ≤ theta j - theta i := by
  rintro ⟨theta, ht⟩
  have h := pathWeight_le w theta ht a vs
  rw [hc, sub_self] at h
  have hp' : (0 : ℝ) < (pathWeight w a vs : ℝ) := by exact_mod_cast hp
  exact (not_lt_of_ge h) hp'

/-- Coverage rule for closed interval subdivision, including split endpoints. -/
theorem split_sound {V : Type} (P Good : (V → ℝ) → Prop) (i : V) (q : ℚ)
    (hl : ∀ x, P x → x i ≤ (q : ℝ) → Good x)
    (hr : ∀ x, P x → (q : ℝ) ≤ x i → Good x) :
    ∀ x, P x → Good x := by
  intro x hx
  rcases le_total (x i) (q : ℝ) with h | h
  · exact hl x hx h
  · exact hr x hx h

/-- Recursive coverage certificate. Leaf validity still requires a proved
exclusion or localization theorem; it is not a search completion flag. -/
inductive CoverTree (V : Type) where
  | leaf (tag : ℕ)
  | split (i : V) (cut : ℚ) (left right : CoverTree V)

def CoverTree.Valid {V : Type} (Good : (V → ℝ) → Prop) :
    CoverTree V → ((V → ℝ) → Prop) → Prop
  | .leaf _, P => ∀ x, P x → Good x
  | .split i cut l r, P =>
      l.Valid Good (fun x => P x ∧ x i ≤ (cut : ℝ)) ∧
      r.Valid Good (fun x => P x ∧ (cut : ℝ) ≤ x i)

/-- Every point in a valid root box reaches a valid leaf. -/
theorem CoverTree.sound {V : Type} (Good : (V → ℝ) → Prop)
    (t : CoverTree V) (P : (V → ℝ) → Prop) (h : t.Valid Good P) :
    ∀ x, P x → Good x := by
  induction t generalizing P with
  | leaf tag => exact h
  | split i cut l r ihl ihr =>
    change l.Valid Good (fun x => P x ∧ x i ≤ (cut : ℝ)) ∧
      r.Valid Good (fun x => P x ∧ (cut : ℝ) ≤ x i) at h
    intro x hx
    rcases le_total (x i) (cut : ℝ) with hcut | hcut
    · exact ihl _ h.1 x ⟨hx, hcut⟩
    · exact ihr _ h.2 x ⟨hx, hcut⟩

/-- The 19 relevant noncentral centers, including anchor 7.
The anchor fixes two coordinates, leaving 37 free real variables. -/
structure Framework where
  center : Fin 19 → ℝ × ℝ
  b : ℝ

def gap (z : Framework) (i j : Fin 19) : ℝ :=
  ( (z.center i).1 - (z.center j).1 ) ^ 2 +
  ( (z.center i).2 - (z.center j).2 ) ^ 2

def normSq (z : Framework) (i : Fin 19) : ℝ :=
  (z.center i).1 ^ 2 + (z.center i).2 ^ 2

/-- The 26 contacts of GLOBAL_EXACT.md §5, in the documented order. -/
def contacts : Fin 26 → Fin 19 × Fin 19 :=
  ![(0,1),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6),
    (0,9),(1,11),(2,12),(2,13),(3,14),(4,16),(5,18),(6,7),
    (7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14),
    (14,15),(15,16),(16,17),(17,18)]

theorem contact_distinct (i : Fin 26) :
    (contacts i).1 ≠ (contacts i).2 := by
  fin_cases i <;> decide

/-- Residual indices 26..36 correspond to outer centers 8..18. -/
def wallIndex (i : Fin 37) : Fin 19 :=
  ⟨i.val - 26 + 8, by omega⟩

def residual (z : Framework) (i : Fin 37) : ℝ :=
  if h : i.val < 26 then
    gap z (contacts ⟨i.val, h⟩).1 (contacts ⟨i.val, h⟩).2 - 4
  else
    normSq z (wallIndex i) - z.b ^ 2

/-- Necessary conditions only; not a claim that the framework packs all 21 disks. -/
structure LocalFeasible (z : Framework) : Prop where
  sep : ∀ i j : Fin 19, i ≠ j → 4 ≤ gap z i j
  wall : ∀ i : Fin 19, 8 ≤ i.val → normSq z i = z.b ^ 2
  anchor : z.center 7 = (z.b, 0)

theorem residual_nonneg (z : Framework) (hz : LocalFeasible z)
    (i : Fin 37) (hi : i.val < 26) : 0 ≤ residual z i := by
  simp only [residual, dif_pos hi]
  exact sub_nonneg.mpr (hz.sep _ _ (contact_distinct ⟨i.val, hi⟩))

theorem residual_zero (z : Framework) (hz : LocalFeasible z)
    (i : Fin 37) (hi : 26 ≤ i.val) : residual z i = 0 := by
  simp only [residual, dif_neg (not_lt.mpr hi)]
  exact sub_eq_zero.mpr (hz.wall (wallIndex i) (by simp [wallIndex]))

/-- Scalar quadratic secant identity (the full 37-dimensional matrix is
to be generated from the residual system, not assumed numerically). -/
theorem quadratic_secant (x y : ℝ) :
    x ^ 2 - y ^ 2 = (2 * ((x + y) / 2)) * (x - y) := by ring

/-- Local optimality from a valid last inverse-row certificate. This proves
the sign implication without assuming the contact inequalities are active. -/
theorem local_row_optimality (z root : Framework) (hz : LocalFeasible z)
    (w : Fin 37 → ℝ)
    (hw : ∀ i : Fin 37, i.val < 26 → 0 ≤ w i)
    (hrow : z.b - root.b = ∑ i : Fin 37, w i * residual z i) :
    root.b ≤ z.b := by
  have hs : 0 ≤ ∑ i : Fin 37, w i * residual z i := by
    apply Finset.sum_nonneg
    intro i _
    by_cases hi : i.val < 26
    · exact mul_nonneg (hw i hi) (residual_nonneg z hz i hi)
    · rw [residual_zero z hz i (Nat.le_of_not_gt hi), mul_zero]
  linarith

/-- Enlarging the container preserves the upstream packing predicate. -/
theorem packing_mono {n : ℕ} {R S : ℝ} {c : Fin n → Plane}
    (hc : IsPacking R c) (h : R ≤ S) : IsPacking S c := by
  refine ⟨le_trans hc.1 h, ?_, hc.2.2⟩
  intro i x hx
  exact Metric.mem_closedBall.mpr
    (le_trans (Metric.mem_closedBall.mp (hc.2.1 i hx)) h)

/-- Explicit interface for the missing global search/localization and inverse
row proof. The premises are proof obligations, NOT axioms or verified data. -/
theorem lower_from_localization (root : Framework) (r0 : ℝ)
    (hr0 : r0 < 1 + root.b)
    (hlocal : ∀ R : ℝ, ∀ c : Fin 21 → Plane, IsPacking R c →
      r0 ≤ R → R < 1 + root.b →
      ∃ z : Framework, LocalFeasible z ∧ z.b = R - 1 ∧
        ∃ w : Fin 37 → ℝ, (∀ i : Fin 37, i.val < 26 → 0 ≤ w i) ∧
          z.b - root.b = ∑ i : Fin 37, w i * residual z i) :
    LowerBound 21 (1 + root.b) := by
  intro R c hc
  by_contra! hR
  let S := max R r0
  have hRS : R ≤ S := le_max_left _ _
  have hrS : r0 ≤ S := le_max_right _ _
  have hS : S < 1 + root.b := max_lt hR hr0
  obtain ⟨z, hz, hb, w, hw, hrow⟩ :=
    hlocal S c (packing_mono hc hRS) hrS hS
  have hmin := local_row_optimality z root hz w hw hrow
  linarith

/-- Upstream certificate interface: exact optimality would imply this
rational lower bound once the root isolation is proved. -/
theorem rational_lower_from_exact (root : Framework)
    (hl : LowerBound 21 (1 + root.b))
    (hr : (5252317475 : ℝ) / 1000000000 ≤ 1 + root.b) :
    RadicalLowerBound 21 [(5252317475, 1)] 1000000000 := by
  intro R c hc
  change radical [(5252317475, 1)] 1000000000 ≤ R
  have hv : radical [(5252317475, 1)] 1000000000 =
      (5252317475 : ℝ) / 1000000000 := by norm_num [radical]
  rw [hv]
  exact le_trans hr (hl R c hc)

end CirclePacking21
