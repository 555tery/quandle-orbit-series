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
  ⟨i.val - 26 + 8, by have hi := i.isLt; omega⟩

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
  exact sub_eq_zero.mpr (hz.wall (wallIndex i) (by change 8 ≤ i.val - 26 + 8; omega))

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
    · simp [residual_zero z hz i (Nat.le_of_not_gt hi)]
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


/-- Midpoint and displacement in the affine contact framework. -/
noncomputable def midpoint (z root : Framework) : Framework :=
  ⟨fun i => (((z.center i).1 + (root.center i).1) / 2,
             ((z.center i).2 + (root.center i).2) / 2),
    (z.b + root.b) / 2⟩

def displacement (z root : Framework) : Framework :=
  ⟨fun i => ((z.center i).1 - (root.center i).1,
             (z.center i).2 - (root.center i).2),
    z.b - root.b⟩

/-- The Jacobian applied to a displacement; no floating-point differentiation. -/
def linearizedResidual (x d : Framework) (i : Fin 37) : ℝ :=
  if h : i.val < 26 then
    let p := (contacts ⟨i.val, h⟩).1
    let q := (contacts ⟨i.val, h⟩).2
    2 * ((x.center p).1 - (x.center q).1) *
      ((d.center p).1 - (d.center q).1) +
    2 * ((x.center p).2 - (x.center q).2) *
      ((d.center p).2 - (d.center q).2)
  else
    let p := wallIndex i
    2 * (x.center p).1 * (d.center p).1 +
    2 * (x.center p).2 * (d.center p).2 - 2 * x.b * d.b

/-- The exact secant identity for every one of the 37 quadratic residuals. -/
theorem exact_secant (z root : Framework) (i : Fin 37) :
    residual z i - residual root i =
      linearizedResidual (midpoint z root) (displacement z root) i := by
  by_cases h : i.val < 26
  · simp only [residual, linearizedResidual, dif_pos h, gap, midpoint, displacement]
    ring
  · simp only [residual, linearizedResidual, dif_neg h, normSq, midpoint, displacement]
    ring

/-- An inverse row for the midpoint Jacobian implies the precise secant
certificate needed for local optimality. It suffices to restrict the
displacement to the fixed anchor subspace. -/
theorem local_of_midpoint_row (z root : Framework) (hz : LocalFeasible z)
    (hroot : ∀ i : Fin 37, residual root i = 0)
    (hanchor : root.center 7 = (root.b, 0))
    (v : Fin 37 → ℝ)
    (hv : ∀ i : Fin 37, i.val < 26 → 0 ≤ v i)
    (hrow : ∀ d : Framework, d.center 7 = (d.b, 0) →
      d.b = ∑ i : Fin 37, v i * linearizedResidual (midpoint z root) d i) :
    root.b ≤ z.b := by
  have hd : (displacement z root).center 7 = ((displacement z root).b, 0) := by
    simp [displacement, hz.anchor, hanchor]
  have h := hrow (displacement z root) hd
  have he (i : Fin 37) :
      linearizedResidual (midpoint z root) (displacement z root) i =
        residual z i := by
    rw [← exact_secant, hroot i, sub_zero]
  apply local_row_optimality z root hz v hv
  change z.b - root.b = _ at h
  simpa only [he] using h

section RowPerturbation

variable {n : ℕ}

def l1 (v : Fin n → ℝ) : ℝ := ∑ i, |v i|

/-- An exact finite-dimensional row estimate. For v - w = v E and
max_i sum_j |E_ij| <= eta < 1, bound the error by
||w||_1 eta/(1-eta). No assumption that approximate inverses are exact. -/
theorem row_perturbation (w v : Fin n → ℝ) (E : Fin n → Fin n → ℝ)
    (eta : ℝ) (heta0 : 0 ≤ eta) (heta : eta < 1)
    (hE : ∀ i, (∑ j : Fin n, |E i j|) ≤ eta)
    (heq : ∀ j, v j - w j = ∑ i : Fin n, v i * E i j) :
    l1 (fun j => v j - w j) ≤ l1 w * eta / (1 - eta) := by
  have hpoint (j : Fin n) :
      |v j - w j| ≤ ∑ i : Fin n, |v i| * |E i j| := by
    rw [heq j]
    apply abs_le.mpr
    constructor
    · rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← abs_mul]
      exact neg_abs_le _
    · apply Finset.sum_le_sum
      intro i _
      rw [← abs_mul]
      exact le_abs_self _
  have hErr : l1 (fun j => v j - w j) ≤ l1 v * eta := by
    unfold l1
    calc
      (∑ j : Fin n, |v j - w j|) ≤
          ∑ j : Fin n, ∑ i : Fin n, |v i| * |E i j| :=
        Finset.sum_le_sum (fun j _ => hpoint j)
      _ = ∑ i : Fin n, ∑ j : Fin n, |v i| * |E i j| := Finset.sum_comm
      _ = ∑ i : Fin n, |v i| * (∑ j : Fin n, |E i j|) := by
        simp only [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, |v i| * eta :=
        Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hE i) (abs_nonneg _))
      _ = (∑ i : Fin n, |v i|) * eta := by rw [Finset.sum_mul]
  have hV : l1 v ≤ l1 w + l1 (fun j => v j - w j) := by
    unfold l1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := abs_add_le (w i) (v i - w i)
    have hident : w i + (v i - w i) = v i := by ring
    simpa only [hident] using h
  apply (le_div_iff₀ (sub_pos.mpr heta)).2
  have hprod := mul_le_mul_of_nonneg_right hV heta0
  nlinarith

/-- A strict error margin in the row 1-norm preserves each positive entry. -/
theorem row_entry_pos (w v : Fin n → ℝ) (j : Fin n) (e : ℝ)
    (hErr : l1 (fun i => v i - w i) ≤ e) (hm : e < w j) :
    0 < v j := by
  have hcoord : |v j - w j| ≤ l1 (fun i => v i - w i) := by
    unfold l1
    exact Finset.single_le_sum (fun i _ => abs_nonneg (v i - w i))
      (Finset.mem_univ j)
  have h := (abs_le.mp (le_trans hcoord hErr)).1
  linarith

end RowPerturbation

/-- The precise numerical margin claimed in the manuscript is sufficient
to make the first 26 components of the exact inverse row positive.
The two numerical premises must still be proved from certificate data. -/
theorem n21_row_sign (w v : Fin 37 → ℝ)
    (hErr : l1 (fun j => v j - w j) ≤ (482 : ℝ) / 1000000)
    (hm : ∀ j : Fin 37, j.val < 26 → (3358 : ℝ) / 1000000 < w j) :
    ∀ j : Fin 37, j.val < 26 → 0 ≤ v j := by
  intro j hj
  apply le_of_lt (row_entry_pos w v j _ hErr ?_)
  have h := hm j hj
  linarith


section CartesianPacking

open LeapsInBounds.Proofs.CircleInCircleBasic

def centerSq (p : Plane) : ℝ := p 0 ^ 2 + p 1 ^ 2

def distanceSq (p q : Plane) : ℝ :=
  (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

theorem distanceSq_symm (p q : Plane) : distanceSq p q = distanceSq q p := by
  unfold distanceSq
  ring

/-- Coordinate version of the authoritative closed-disk predicate. -/
theorem packing_coordinates {n : ℕ} {R : ℝ} {c : Fin n → Plane}
    (h : IsPacking R c) :
    (∀ i, centerSq (c i) ≤ (R - 1) ^ 2) ∧
      (∀ i j, i ≠ j → 4 ≤ distanceSq (c i) (c j)) := by
  refine ⟨?_, ?_⟩
  · intro i
    exact (center_norm_sq (h.2.1 i)).2
  · intro i j hij
    exact four_le_dist_sq h hij

/-- Converse coordinate criterion, so transformed centers really give a
packing in the upstream sense, rather than a different optimization model. -/
theorem packing_of_coordinates {n : ℕ} {R : ℝ} {c : Fin n → Plane}
    (hR : 1 ≤ R)
    (hcap : ∀ i, centerSq (c i) ≤ (R - 1) ^ 2)
    (hsep : ∀ i j, i ≠ j → 4 ≤ distanceSq (c i) (c j)) :
    IsPacking R c := by
  refine ⟨by linarith, ?_, ?_⟩
  · intro i p hp
    have hnorm : ‖c i‖ ≤ R - 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hnonneg : 0 ≤ centerSq (c i) := by unfold centerSq; positivity
      have hs := Real.sq_sqrt hnonneg
      have hzero := Real.sqrt_nonneg (centerSq (c i))
      change √(centerSq (c i)) ≤ R - 1
      have h := hcap i
      by_contra! hn
      have hprod := mul_pos (sub_pos.mpr hn)
        (show 0 < √(centerSq (c i)) + (R - 1) by linarith)
      nlinarith
    rw [Metric.mem_closedBall] at hp ⊢
    have ht := dist_triangle p (c i) (0 : Plane)
    simp only [dist_zero_right] at ht ⊢
    linarith
  · intro i j hij
    apply (disjoint_ball_ball_iff one_pos one_pos).2
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    change (1 : ℝ) + 1 ≤ √(distanceSq (c i) (c j))
    have h := hsep i j hij
    have hnn : 0 ≤ distanceSq (c i) (c j) := by linarith
    have hs := Real.sq_sqrt hnn
    have hzero := Real.sqrt_nonneg (distanceSq (c i) (c j))
    by_contra! hn
    have hprod := mul_pos
      (show 0 < 2 - √(distanceSq (c i) (c j)) by linarith)
      (show 0 < 2 + √(distanceSq (c i) (c j)) by linarith)
    nlinarith

/-- One-center replacement lemma used by successive radial projection and
origin replacement. All unaffected pairs retain their old distances. -/
theorem replace_center {n : ℕ} {R : ℝ} {c : Fin n → Plane}
    (hc : IsPacking R c) (i : Fin n) (p : Plane)
    (hp : centerSq p ≤ (R - 1) ^ 2)
    (hd : ∀ j : Fin n, i ≠ j → 4 ≤ distanceSq p (c j)) :
    IsPacking R (Function.update c i p) := by
  have hR := (center_norm_sq (hc.2.1 i)).1
  obtain ⟨hcap, hsep⟩ := packing_coordinates hc
  apply packing_of_coordinates hR
  · intro j
    by_cases h : j = i
    · subst j
      simpa using hp
    · simpa [Function.update_of_ne h] using hcap j
  · intro j k hjk
    by_cases hj : j = i
    · subst j
      have hk : k ≠ i := Ne.symm hjk
      simpa [Function.update_of_ne hk] using hd k hjk
    · by_cases hk : k = i
      · subst k
        have h := hd j (Ne.symm hj)
        rw [distanceSq_symm p (c j)] at h
        simpa [Function.update_of_ne hj] using h
      · simpa [Function.update_of_ne hj, Function.update_of_ne hk] using hsep j k hjk

/-- Cartesian form of the radial projection inequality for a unit direction. -/
theorem radial_projection_cartesian (b r u v x y : ℝ)
    (hr : 0 < r) (hrb : r ≤ b) (huv : u ^ 2 + v ^ 2 = 1)
    (hcap : x ^ 2 + y ^ 2 ≤ b ^ 2)
    (hq : b ^ 2 - 4 ≤ b * r)
    (hsep : 4 ≤ (r * u - x) ^ 2 + (r * v - y) ^ 2) :
    4 ≤ (b * u - x) ^ 2 + (b * v - y) ^ 2 := by
  let s := √(x ^ 2 + y ^ 2)
  have hs : s ^ 2 = x ^ 2 + y ^ 2 :=
    Real.sq_sqrt (by positivity)
  have he (a : ℝ) : (a * u - x) ^ 2 + (a * v - y) ^ 2 =
      a ^ 2 + s ^ 2 - 2 * a * (u * x + v * y) := by
    rw [hs]
    calc
      (a * u - x) ^ 2 + (a * v - y) ^ 2 =
          a ^ 2 * (u ^ 2 + v ^ 2) + (x ^ 2 + y ^ 2) -
            2 * a * (u * x + v * y) := by ring
      _ = a ^ 2 + (x ^ 2 + y ^ 2) - 2 * a * (u * x + v * y) := by
        rw [huv, mul_one]
  rw [he r] at hsep
  rw [he b]
  exact radial_projection b r s (u * x + v * y) hr hrb (by rw [hs]; exact hcap) hq hsep

end CartesianPacking

end CirclePacking21
