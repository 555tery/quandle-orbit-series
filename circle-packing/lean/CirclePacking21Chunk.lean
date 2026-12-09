import CirclePacking21Table

/-! Modular assembly: each chunk may use its own finite subset of the
certified angle tables. Splitting cannot discard any feasible point. -/
namespace CirclePacking21.Chunk

open CirclePacking21.Global CirclePacking21.Trace CirclePacking21.Table

def Bridge (P : (Fin 7 → ℝ) → Prop) : Prop :=
  ∀ (h : HTable) (d : DTable),
    (∀ e ∈ h, wallOK e) → (∀ e ∈ d, pairOK e) →
    ∀ b r, InBox b r → P r →
    ∃ t : Fin 7 → ℝ, Respects (weights h d b) t

def Covers (P : (Fin 7 → ℝ) → Prop) (target b : Box 7) : Prop :=
  ∀ r, InBox b r → P r → InBox target r

theorem chunk_sound (P : (Fin 7 → ℝ) → Prop) (bridge : Bridge P)
    (target b : Box 7) (h : HTable) (d : DTable) (tree : Tree 7 7)
    (hh : ∀ e ∈ h, wallOK e) (hd : ∀ e ∈ d, pairOK e)
    (hc : verify (weights h d) target tree b = true) :
    Covers P target b :=
  verify_sound (weights h d) target P (bridge h d hh hd) tree b hc

theorem merge (P : (Fin 7 → ℝ) → Prop) (target b : Box 7)
    (i : Fin 7) (cut : ℤ)
    (hl : Covers P target (leftBox b i cut))
    (hr : Covers P target (rightBox b i cut)) :
    Covers P target b := by
  intro x hx hp
  rcases le_total (x i) (cut : ℝ) with ha | ha
  · exact hl x (leftBox_cover b x i cut hx ha) hp
  · exact hr x (rightBox_cover b x i cut hx ha) hp

theorem box_eq (b c : Box 7)
    (hl : ∀ i, b.lo i = c.lo i)
    (hh : ∀ i, b.hi i = c.hi i) : b = c := by
  cases b with
  | mk bl bh =>
    cases c with
    | mk cl ch =>
      have h₁ : bl = cl := funext hl
      have h₂ : bh = ch := funext hh
      subst cl
      subst ch
      rfl

theorem all_roots (P : (Fin 7 → ℝ) → Prop) (target : Box 7)
    (roots : List (Box 7)) (h : ∀ b ∈ roots, Covers P target b)
    (x : Fin 7 → ℝ) (hp : P x) (hc : ∃ b ∈ roots, InBox b x) :
    InBox target x := by
  obtain ⟨b,hb,hx⟩ := hc
  exact h b hb x hx hp

end CirclePacking21.Chunk
