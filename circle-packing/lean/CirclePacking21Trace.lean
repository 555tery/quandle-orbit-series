import CirclePacking21Global

/-! Proof-carrying positive cycles, rather than recomputation of closure.
The exported localization forest has a cycle for every rejected leaf.
-/
namespace CirclePacking21.Trace

open CirclePacking21.Global

def weight {k : ℕ} (W : Weights k) (a : Fin k) : List (Fin k) → ℤ
  | [] => 0
  | b :: bs => W a b + weight W b bs

def endpoint {k : ℕ} (a : Fin k) : List (Fin k) → Fin k
  | [] => a
  | b :: bs => endpoint b bs

theorem weight_le {k : ℕ} (W : Weights k) (t : Fin k → ℝ)
    (ht : Respects W t) (a : Fin k) (p : List (Fin k)) :
    (weight W a p : ℝ) ≤ t (endpoint a p) - t a := by
  induction p generalizing a with
  | nil => simp [weight,endpoint]
  | cons b bs ih =>
    simp only [weight,endpoint,Int.cast_add]
    have h := ht a b
    have h' := ih b
    linarith

def cycleOK {k : ℕ} (W : Weights k) (a : Fin k) (p : List (Fin k)) : Bool :=
  decide (endpoint a p = a ∧ 0 < weight W a p)

theorem cycleOK_sound {k : ℕ} (W : Weights k) (a : Fin k) (p : List (Fin k))
    (h : cycleOK W a p = true) : ¬ ∃ t : Fin k → ℝ, Respects W t := by
  have hc : endpoint a p = a ∧ 0 < weight W a p := of_decide_eq_true h
  rintro ⟨t,ht⟩
  have hle := weight_le W t ht a p
  rw [hc.1,sub_self] at hle
  have hp : (0 : ℝ) < (weight W a p : ℝ) := by exact_mod_cast hc.2
  linarith

inductive Tree (n k : ℕ) where
  | inside
  | cycle (a : Fin k) (p : List (Fin k))
  | split (i : Fin n) (cut : ℤ) (l r : Tree n k)

def verify {n k : ℕ} (W : Box n → Weights k) (target : Box n) :
    Tree n k → Box n → Bool
  | .inside,b => Global.inside b target
  | .cycle a p,b => cycleOK (W b) a p
  | .split i cut l r,b =>
    verify W target l (leftBox b i cut) &&
    verify W target r (rightBox b i cut)

theorem verify_sound {n k : ℕ} (W : Box n → Weights k) (target : Box n)
    (P : (Fin n → ℝ) → Prop)
    (bridge : ∀ b r, InBox b r → P r → ∃ t : Fin k → ℝ, Respects (W b) t)
    (tree : Tree n k) (b : Box n) (h : verify W target tree b = true) :
    ∀ r, InBox b r → P r → InBox target r := by
  induction tree generalizing b with
  | inside =>
    intro r hr _
    exact inside_sound b target r h hr
  | cycle a p =>
    intro r hr hp
    exact False.elim (cycleOK_sound (W b) a p h (bridge b r hr hp))
  | split i cut l r ihl ihr =>
    change (verify W target l (leftBox b i cut) &&
      verify W target r (rightBox b i cut)) = true at h
    have hl : verify W target l (leftBox b i cut) = true := by
      cases he : verify W target l (leftBox b i cut) with
      | false => simp [he] at h
      | true => rfl
    have hr : verify W target r (rightBox b i cut) = true := by
      cases he : verify W target r (rightBox b i cut) with
      | false => simp [he] at h
      | true => rfl
    intro x hx hp
    rcases le_total (x i) (cut : ℝ) with ha | ha
    · exact ihl _ hl x (leftBox_cover b x i cut hx ha) hp
    · exact ihr _ hr x (rightBox_cover b x i cut hx ha) hp

/-- Check separately generated trees; a theorem per root avoids a single
407,302-node reduction in the kernel. -/
theorem forest_sound {n k : ℕ} (W : Box n → Weights k) (target : Box n)
    (P : (Fin n → ℝ) → Prop)
    (bridge : ∀ b r, InBox b r → P r → ∃ t : Fin k → ℝ, Respects (W b) t)
    (forest : List (Box n × Tree n k))
    (checks : ∀ bt ∈ forest, verify W target bt.2 bt.1 = true)
    (x : Fin n → ℝ) (hx : P x)
    (hcover : ∃ bt ∈ forest, InBox bt.1 x) : InBox target x := by
  obtain ⟨bt,hbt,hbox⟩ := hcover
  exact verify_sound W target P bridge bt.2 bt.1 (checks bt hbt) x hbox hx

#print axioms verify_sound

end CirclePacking21.Trace
