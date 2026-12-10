import CirclePacking21Propagation

/-! A single sound replay theorem for the original interval algorithm.
No terminal/budget exhaustion can count as exclusion. Origin reduction
has existential semantics, while all other moves retain the old vector. -/
namespace CirclePacking21.Replay

open CirclePacking21.Global CirclePacking21.Propagation

def HasPoint {n : ℕ} (P : (Fin n → ℝ) → Prop) (b : Box n) : Prop :=
  ∃ x, InBox b x ∧ P x

/-- The labels of rejected leaves are supplied by an executable
arithmetic checker. The verifier need not reproduce search heuristics. -/
inductive Tree (n : ℕ) (R : Type) where
  | reject (rule : R)
  | terminal
  | split (i : Fin n) (cut : ℤ) (left right : Tree n R)
  | shaveLo (i : Fin n) (cut : ℤ) (rule : R) (rest : Tree n R)
  | shaveHi (i : Fin n) (cut : ℤ) (rule : R) (rest : Tree n R)
  | origin (i : Fin n) (rest : Tree n R)
  | tighten (i : Fin n) (cut : ℤ) (rule : R) (rest : Tree n R)

/-- All checks are Boolean. In particular, terminal is allowed only
when the concrete terminal predicate holds. -/
def verify {n : ℕ} {R : Type} (reject : Box n → R → Bool)
    (originOK : Box n → Fin n → Bool) (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool) :
    Tree n R → Box n → Bool
  | .reject r, b => reject b r
  | .terminal, b => terminalOK b
  | .split i c l r, b =>
      verify reject originOK terminalOK tightenOK l (leftBox b i c) &&
      verify reject originOK terminalOK tightenOK r (rightBox b i c)
  | .shaveLo i c rule rest, b =>
      reject (leftBox b i c) rule &&
      verify reject originOK terminalOK tightenOK rest (rightBox b i c)
  | .shaveHi i c rule rest, b =>
      reject (rightBox b i c) rule &&
      verify reject originOK terminalOK tightenOK rest (leftBox b i c)
  | .origin i rest, b =>
      originOK b i && verify reject originOK terminalOK tightenOK rest (zeroBox b i)
  | .tighten i c rule rest, b =>
      tightenOK b i c rule &&
      verify reject originOK terminalOK tightenOK rest (rightBox b i c)

private theorem both_true (a b : Bool) (h : (a && b) = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

/-- One theorem handles every original cyclic class. The conclusion Q
can be False for an excluded class or existence in a canonical target
for the seven non-excluded 13+8 classes. -/
theorem verify_sound {n : ℕ} {R : Type}
    (P : (Fin n → ℝ) → Prop) (Q : Prop)
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (hreject : ∀ b r, reject b r = true → ¬ HasPoint P b)
    (horigin : ∀ b i, originOK b i = true → HasPoint P b → HasPoint P (zeroBox b i))
    (hterminal : ∀ b, terminalOK b = true → HasPoint P b → Q)
    (htighten : ∀ b i c r, tightenOK b i c r = true →
      HasPoint P b → HasPoint P (rightBox b i c))
    (tr : Tree n R) (b : Box n)
    (hc : verify reject originOK terminalOK tightenOK tr b = true)
    (hp : HasPoint P b) : Q := by
  induction tr generalizing b with
  | reject r =>
    exact False.elim (hreject b r hc hp)
  | terminal =>
    exact hterminal b hc hp
  | split i c l r ihl ihr =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    obtain ⟨x,hx,hp⟩ := hp
    rcases le_total (x i) (c:ℝ) with hl | hu
    · exact ihl _ h.1 ⟨x,leftBox_cover b x i c hx hl,hp⟩
    · exact ihr _ h.2 ⟨x,rightBox_cover b x i c hx hu,hp⟩
  | shaveLo i c rule rest ih =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    obtain ⟨x,hx,hp⟩ := hp
    have hz := shave_lower P b i c (fun y hy hpy => hreject _ rule h.1 ⟨y,hy,hpy⟩)
      x hx hp
    exact ih _ h.2 ⟨x,hz,hp⟩
  | shaveHi i c rule rest ih =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    obtain ⟨x,hx,hp⟩ := hp
    have hz := shave_upper P b i c (fun y hy hpy => hreject _ rule h.1 ⟨y,hy,hpy⟩)
      x hx hp
    exact ih _ h.2 ⟨x,hz,hp⟩
  | origin i rest ih =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    exact ih _ h.2 (horigin b i h.1 hp)
  | tighten i c rule rest ih =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    exact ih _ h.2 (htighten b i c rule h.1 hp)

/-- A terminal-disabled tree is a genuine exclusion certificate. -/
theorem excluded {n : ℕ} {R : Type}
    (P : (Fin n → ℝ) → Prop)
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (hr : ∀ b r, reject b r = true → ¬ HasPoint P b)
    (ho : ∀ b i, originOK b i = true → HasPoint P b → HasPoint P (zeroBox b i))
    (ht : ∀ b i c r, tightenOK b i c r = true →
      HasPoint P b → HasPoint P (rightBox b i c))
    (tr : Tree n R) (b : Box n)
    (hc : verify reject originOK (fun _ => false) tightenOK tr b = true) :
    ¬ HasPoint P b := by
  intro hp
  exact verify_sound P False reject originOK (fun _ => false) tightenOK hr ho
    (by intro b h; simp at h) ht tr b hc hp

/-- The actual lower-bound propagation is not a strict rejection of
the closed half: equality at the cut is allowed. -/
theorem tighten_triangle {n : ℕ} (P : (Fin n → ℝ) → Prop)
    (b : Box n) (i j : Fin n) (p cut : ℤ)
    (hij : i ≠ j)
    (hpair : ∀ x, P x → ((p-1:ℤ):ℝ) ≤ x i+x j)
    (hc : cut ≤ p-1-b.hi j) :
    HasPoint P b → HasPoint P (rightBox b i cut) := by
  rintro ⟨x,hx,hp⟩
  have ht := hpair x hp
  have hu := (hx j).2
  have hcut : (cut:ℝ) ≤ ((p-1:ℤ):ℝ)-(b.hi j:ℝ) := by exact_mod_cast hc
  exact ⟨x,rightBox_cover b x i cut hx (by linarith),hp⟩

/-- Empty intervals can never contain a witness. -/
theorem empty_reject {n : ℕ} (P : (Fin n → ℝ) → Prop)
    (b : Box n) (i : Fin n) (h : b.hi i < b.lo i) :
    ¬ HasPoint P b := by
  rintro ⟨x,hx,_⟩
  have hl := (hx i).1
  have hu := (hx i).2
  have hh : (b.hi i:ℝ) < (b.lo i:ℝ) := by exact_mod_cast h
  linarith


/-- Extract exactly the terminal boxes of the archived search tree.
Rejected leaves contribute no boxes. Origin moves retain only the
transformed witness, as in the original upper_cover algorithm. -/
def frontier {n : ℕ} {R : Type} : Tree n R → Box n → List (Box n)
  | .reject _, _ => []
  | .terminal, b => [b]
  | .split i c l r, b =>
      frontier l (leftBox b i c) ++ frontier r (rightBox b i c)
  | .shaveLo i c _ rest, b => frontier rest (rightBox b i c)
  | .shaveHi i c _ rest, b => frontier rest (leftBox b i c)
  | .origin i rest, b => frontier rest (zeroBox b i)
  | .tighten i c _ rest, b => frontier rest (rightBox b i c)

/-- A checked cover yields an actual feasible witness in its extracted
frontier. This proves coverage, not merely the number of terminal
boxes reported by the search. -/
theorem frontier_sound {n : ℕ} {R : Type}
    (P : (Fin n → ℝ) → Prop)
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (hreject : ∀ b r, reject b r = true → ¬ HasPoint P b)
    (horigin : ∀ b i, originOK b i = true → HasPoint P b → HasPoint P (zeroBox b i))
    (htighten : ∀ b i c r, tightenOK b i c r = true →
      HasPoint P b → HasPoint P (rightBox b i c))
    (tr : Tree n R) (b : Box n)
    (hc : verify reject originOK terminalOK tightenOK tr b = true)
    (hp : HasPoint P b) :
    ∃ d ∈ frontier tr b, HasPoint P d ∧ terminalOK d = true := by
  induction tr generalizing b with
  | reject r =>
    exact False.elim (hreject b r hc hp)
  | terminal =>
    exact ⟨b,by simp [frontier],hp,hc⟩
  | split i c l r ihl ihr =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    obtain ⟨x,hx,hp⟩ := hp
    rcases le_total (x i) (c:ℝ) with hl | hu
    · obtain ⟨d,hd,hP,hT⟩ := ihl _ h.1 ⟨x,leftBox_cover b x i c hx hl,hp⟩
      exact ⟨d,by simp only [frontier,List.mem_append]; exact Or.inl hd,hP,hT⟩
    · obtain ⟨d,hd,hP,hT⟩ := ihr _ h.2 ⟨x,rightBox_cover b x i c hx hu,hp⟩
      exact ⟨d,by simp only [frontier,List.mem_append]; exact Or.inr hd,hP,hT⟩
  | shaveLo i c rule rest ih =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    obtain ⟨x,hx,hp⟩ := hp
    have hz := shave_lower P b i c
      (fun y hy hpy => hreject _ rule h.1 ⟨y,hy,hpy⟩) x hx hp
    exact ih _ h.2 ⟨x,hz,hp⟩
  | shaveHi i c rule rest ih =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    obtain ⟨x,hx,hp⟩ := hp
    have hz := shave_upper P b i c
      (fun y hy hpy => hreject _ rule h.1 ⟨y,hy,hpy⟩) x hx hp
    exact ih _ h.2 ⟨x,hz,hp⟩
  | origin i rest ih =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    exact ih _ h.2 (horigin b i h.1 hp)
  | tighten i c rule rest ih =>
    simp only [verify] at hc
    have h := both_true _ _ hc
    exact ih _ h.2 (htighten b i c rule h.1 hp)

#print axioms frontier_sound

#print axioms verify_sound
#print axioms excluded
#print axioms tighten_triangle

end CirclePacking21.Replay
