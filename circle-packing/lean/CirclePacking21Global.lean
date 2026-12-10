import Mathlib

/-!
Executable exact checker for a branch-and-bound cover. The soundness theorem
is conditional on a proved geometric bridge assigning necessary difference
constraints to each box. It does not trust solver completion counters.
-/

namespace CirclePacking21.Global

abbrev Weights (k : ℕ) := Fin k → Fin k → ℤ

def Respects {k : ℕ} (W : Weights k) (theta : Fin k → ℝ) : Prop :=
  ∀ i j, (W i j : ℝ) ≤ theta j - theta i

def relax {k : ℕ} (W : Weights k) (s : Fin k) : Weights k :=
  fun i j => max (W i j) (W i s + W s j)

/-- Simultaneous Floyd max-plus update preserves every feasible potential. -/
theorem relax_sound {k : ℕ} (W : Weights k) (theta : Fin k → ℝ)
    (h : Respects W theta) (s : Fin k) : Respects (relax W s) theta := by
  intro i j
  have h1 := h i j
  have h2 := h i s
  have h3 := h s j
  have hs : ((W i s + W s j : ℤ) : ℝ) ≤ theta j - theta i := by
    push_cast
    linarith
  change ((max (W i j) (W i s + W s j) : ℤ) : ℝ) ≤ _
  rcases le_total (W i j) (W i s + W s j) with hab | hba
  · rw [max_eq_right hab]
    exact hs
  · rw [max_eq_left hba]
    exact h1

def close {k : ℕ} (W : Weights k) : List (Fin k) → Weights k
  | [] => W
  | s :: ss => close (relax W s) ss

theorem close_sound {k : ℕ} (W : Weights k) (theta : Fin k → ℝ)
    (h : Respects W theta) (ss : List (Fin k)) :
    Respects (close W ss) theta := by
  induction ss generalizing W with
  | nil => exact h
  | cons s ss ih => exact ih (relax W s) (relax_sound W theta h s)

def closed {k : ℕ} (W : Weights k) : Weights k :=
  close W (List.ofFn fun i : Fin k => i)

def rejects {k : ℕ} (W : Weights k) : Bool :=
  decide (∃ i : Fin k, 0 < closed W i i)

/-- A strictly positive diagonal after closure is a certified contradiction. -/
theorem rejects_sound {k : ℕ} (W : Weights k) (h : rejects W = true) :
    ¬ ∃ theta : Fin k → ℝ, Respects W theta := by
  rintro ⟨theta, ht⟩
  have he : ∃ i : Fin k, 0 < closed W i i := of_decide_eq_true h
  obtain ⟨i, hi⟩ := he
  have hc := close_sound W theta ht (List.ofFn fun i : Fin k => i)
  have hz := hc i i
  change (closed W i i : ℝ) ≤ theta i - theta i at hz
  rw [sub_self] at hz
  have hp : (0 : ℝ) < (closed W i i : ℝ) := by exact_mod_cast hi
  exact (not_lt_of_ge hz) hp

structure Box (n : ℕ) where
  lo : Fin n → ℤ
  hi : Fin n → ℤ


/-- Decidable box equality compares all integer endpoints, rather than
relying on classical equality of functions. This is used by the kernel
to check intermediate stack checkpoints of a certificate. -/
instance {n : ℕ} : DecidableEq (Box n) := fun a b =>
  decidable_of_iff (∀ i : Fin n, a.lo i = b.lo i ∧ a.hi i = b.hi i) (by
    constructor
    · intro h
      cases a with
      | mk al ah =>
        cases b with
        | mk bl bh =>
          have hl : al = bl := funext fun i => (h i).1
          have hh : ah = bh := funext fun i => (h i).2
          subst bl
          subst bh
          rfl
    · rintro rfl i
      exact ⟨rfl,rfl⟩)

def InBox {n : ℕ} (b : Box n) (r : Fin n → ℝ) : Prop :=
  ∀ i, (b.lo i : ℝ) ≤ r i ∧ r i ≤ (b.hi i : ℝ)

def leftBox {n : ℕ} (b : Box n) (i : Fin n) (cut : ℤ) : Box n :=
  ⟨b.lo, Function.update b.hi i cut⟩

def rightBox {n : ℕ} (b : Box n) (i : Fin n) (cut : ℤ) : Box n :=
  ⟨Function.update b.lo i cut, b.hi⟩

theorem leftBox_cover {n : ℕ} (b : Box n) (r : Fin n → ℝ)
    (i : Fin n) (cut : ℤ) (hb : InBox b r) (hr : r i ≤ (cut : ℝ)) :
    InBox (leftBox b i cut) r := by
  intro j
  refine ⟨(hb j).1, ?_⟩
  by_cases hj : j = i
  · subst j
    simpa [leftBox] using hr
  · simpa [leftBox, Function.update_of_ne hj] using (hb j).2

theorem rightBox_cover {n : ℕ} (b : Box n) (r : Fin n → ℝ)
    (i : Fin n) (cut : ℤ) (hb : InBox b r) (hr : (cut : ℝ) ≤ r i) :
    InBox (rightBox b i cut) r := by
  intro j
  refine ⟨?_, (hb j).2⟩
  by_cases hj : j = i
  · subst j
    simpa [rightBox] using hr
  · simpa [rightBox, Function.update_of_ne hj] using (hb j).1

def inside {n : ℕ} (b target : Box n) : Bool :=
  decide (∀ i, target.lo i ≤ b.lo i ∧ b.hi i ≤ target.hi i)

theorem inside_sound {n : ℕ} (b target : Box n) (r : Fin n → ℝ)
    (hc : inside b target = true) (hr : InBox b r) : InBox target r := by
  have h : ∀ i, target.lo i ≤ b.lo i ∧ b.hi i ≤ target.hi i :=
    of_decide_eq_true hc
  intro i
  have hl : (target.lo i : ℝ) ≤ (b.lo i : ℝ) := by exact_mod_cast (h i).1
  have hu : (b.hi i : ℝ) ≤ (target.hi i : ℝ) := by exact_mod_cast (h i).2
  exact ⟨le_trans hl (hr i).1, le_trans (hr i).2 hu⟩

/-- The certificate has no unprocessed/terminal-success case.
A leaf either proves an exclusion or is contained in the target. -/
inductive Certificate (n : ℕ) where
  | cycle
  | localized
  | split (i : Fin n) (cut : ℤ) (left right : Certificate n)

def check {n k : ℕ} (weights : Box n → Weights k) (target : Box n) :
    Certificate n → Box n → Bool
  | .cycle, b => rejects (weights b)
  | .localized, b => inside b target
  | .split i cut l r, b =>
    check weights target l (leftBox b i cut) &&
    check weights target r (rightBox b i cut)

/-- Complete root coverage with a mechanically checked leaf predicate.
The geometric bridge must be proved separately for the actual tables. -/
theorem check_sound {n k : ℕ} (weights : Box n → Weights k)
    (target : Box n) (P : (Fin n → ℝ) → Prop)
    (hbridge : ∀ b r, InBox b r → P r →
      ∃ theta : Fin k → ℝ, Respects (weights b) theta)
    (cert : Certificate n) (b : Box n) (hc : check weights target cert b = true) :
    ∀ r, InBox b r → P r → InBox target r := by
  induction cert generalizing b with
  | cycle =>
    intro r hr hp
    exact False.elim (rejects_sound (weights b) hc (hbridge b r hr hp))
  | localized =>
    intro r hr _
    exact inside_sound b target r hc hr
  | split i cut l r ihl ihr =>
    change (check weights target l (leftBox b i cut) &&
      check weights target r (rightBox b i cut)) = true at hc
    have hl : check weights target l (leftBox b i cut) = true := by
      cases h : check weights target l (leftBox b i cut) with
      | false => simp [h] at hc
      | true => rfl
    have hh : check weights target r (rightBox b i cut) = true := by
      cases h : check weights target r (rightBox b i cut) with
      | false => simp [h] at hc
      | true => rfl
    intro x hx hp
    rcases le_total (x i) (cut : ℝ) with ha | ha
    · exact ihl (leftBox b i cut) hl x (leftBox_cover b x i cut hx ha) hp
    · exact ihr (rightBox b i cut) hh x (rightBox_cover b x i cut hx ha) hp

/-- The two elementary constraints used in the original radial shaving. -/
theorem triangle_lower (ri rj hj p : ℝ)
    (hpair : p ≤ ri + rj) (hupper : rj ≤ hj) : p - hj ≤ ri := by
  linarith

theorem arc_upper (theta_i theta_j : ℝ) (w tau : ℤ)
    (h : (w : ℝ) ≤ theta_i - theta_j) :
    theta_j - theta_i + (tau : ℝ) ≤ -(w : ℝ) + (tau : ℝ) := by
  linarith

end CirclePacking21.Global
