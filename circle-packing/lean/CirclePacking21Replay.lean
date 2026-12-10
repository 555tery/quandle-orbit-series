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


/-! Linear certificate format. Python chooses every event; Lean only
checks the supplied event and updates a stack of outstanding boxes.
No search heuristic, branching choice, or numerical solver runs here. -/

inductive Event (n : ℕ) (R : Type) where
  | reject (rule : R)
  | terminal
  | split (i : Fin n) (cut : ℤ)
  | shaveLo (i : Fin n) (cut : ℤ) (rule : R)
  | shaveHi (i : Fin n) (cut : ℤ) (rule : R)
  | origin (i : Fin n)
  | tighten (i : Fin n) (cut : ℤ) (rule : R)

def step {n : ℕ} {R : Type} (reject : Box n → R → Bool)
    (originOK : Box n → Fin n → Bool) (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (e : Event n R) : List (Box n) → Option (List (Box n))
  | [] => none
  | b :: bs =>
    match e with
    | .reject r => if reject b r then some bs else none
    | .terminal => if terminalOK b then some bs else none
    | .split i c => some (leftBox b i c :: rightBox b i c :: bs)
    | .shaveLo i c r =>
      if reject (leftBox b i c) r then some (rightBox b i c :: bs) else none
    | .shaveHi i c r =>
      if reject (rightBox b i c) r then some (leftBox b i c :: bs) else none
    | .origin i => if originOK b i then some (zeroBox b i :: bs) else none
    | .tighten i c r =>
      if tightenOK b i c r then some (rightBox b i c :: bs) else none

/-- A successful step either establishes Q or preserves existence
of a feasible point in the outstanding stack. -/
theorem step_sound {n : ℕ} {R : Type}
    (P : (Fin n → ℝ) → Prop) (Q : Prop)
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (hreject : ∀ b r, reject b r = true → ¬ HasPoint P b)
    (horigin : ∀ b i, originOK b i = true → HasPoint P b → HasPoint P (zeroBox b i))
    (hterminal : ∀ b, terminalOK b = true → HasPoint P b → Q)
    (htighten : ∀ b i c r, tightenOK b i c r = true →
      HasPoint P b → HasPoint P (rightBox b i c))
    (e : Event n R) (bs cs : List (Box n))
    (h : step reject originOK terminalOK tightenOK e bs = some cs)
    (hp : ∃ b ∈ bs, HasPoint P b) :
    Q ∨ ∃ b ∈ cs, HasPoint P b := by
  cases bs with
  | nil => simp [step] at h
  | cons b bs =>
    obtain ⟨d,hd,hp⟩ := hp
    simp only [List.mem_cons] at hd
    cases e with
    | reject r =>
      by_cases hr : reject b r = true
      · simp [step,hr] at h
        subst cs
        rcases hd with he | hd
        · subst d
          exact False.elim (hreject b r hr hp)
        · exact Or.inr ⟨d,hd,hp⟩
      · simp [step,hr] at h
    | terminal =>
      by_cases ht : terminalOK b = true
      · simp [step,ht] at h
        subst cs
        rcases hd with he | hd
        · subst d
          exact Or.inl (hterminal b ht hp)
        · exact Or.inr ⟨d,hd,hp⟩
      · simp [step,ht] at h
    | split i c =>
      simp [step] at h
      subst cs
      rcases hd with he | hd
      · subst d
        obtain ⟨x,hx,hp⟩ := hp
        rcases le_total (x i) (c:ℝ) with hl | hu
        · exact Or.inr ⟨leftBox b i c,by simp,x,leftBox_cover b x i c hx hl,hp⟩
        · exact Or.inr ⟨rightBox b i c,by simp,x,rightBox_cover b x i c hx hu,hp⟩
      · exact Or.inr ⟨d,by simp [hd],hp⟩
    | shaveLo i c r =>
      by_cases hr : reject (leftBox b i c) r = true
      · simp [step,hr] at h
        subst cs
        rcases hd with he | hd
        · subst d
          obtain ⟨x,hx,hp⟩ := hp
          have hz := shave_lower P b i c
            (fun y hy hpy => hreject _ r hr ⟨y,hy,hpy⟩) x hx hp
          exact Or.inr ⟨rightBox b i c,by simp,x,hz,hp⟩
        · exact Or.inr ⟨d,by simp [hd],hp⟩
      · simp [step,hr] at h
    | shaveHi i c r =>
      by_cases hr : reject (rightBox b i c) r = true
      · simp [step,hr] at h
        subst cs
        rcases hd with he | hd
        · subst d
          obtain ⟨x,hx,hp⟩ := hp
          have hz := shave_upper P b i c
            (fun y hy hpy => hreject _ r hr ⟨y,hy,hpy⟩) x hx hp
          exact Or.inr ⟨leftBox b i c,by simp,x,hz,hp⟩
        · exact Or.inr ⟨d,by simp [hd],hp⟩
      · simp [step,hr] at h
    | origin i =>
      by_cases ho : originOK b i = true
      · simp [step,ho] at h
        subst cs
        rcases hd with he | hd
        · subst d
          exact Or.inr ⟨zeroBox b i,by simp,horigin b i ho hp⟩
        · exact Or.inr ⟨d,by simp [hd],hp⟩
      · simp [step,ho] at h
    | tighten i c r =>
      by_cases ht : tightenOK b i c r = true
      · simp [step,ht] at h
        subst cs
        rcases hd with he | hd
        · subst d
          exact Or.inr ⟨rightBox b i c,by simp,htighten b i c r ht hp⟩
        · exact Or.inr ⟨d,by simp [hd],hp⟩
      · simp [step,ht] at h

/-- Tail-recursive linear replay. An invalid event is rejected even
if it occurs after the pending stack is already empty. -/
def runEvents {n : ℕ} {R : Type} (reject : Box n → R → Bool)
    (originOK : Box n → Fin n → Bool) (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool) :
    List (Event n R) → List (Box n) → Option (List (Box n))
  | [], bs => some bs
  | e :: es, bs =>
    match step reject originOK terminalOK tightenOK e bs with
    | none => none
    | some cs => runEvents reject originOK terminalOK tightenOK es cs

theorem runEvents_sound {n : ℕ} {R : Type}
    (P : (Fin n → ℝ) → Prop) (Q : Prop)
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (hreject : ∀ b r, reject b r = true → ¬ HasPoint P b)
    (horigin : ∀ b i, originOK b i = true → HasPoint P b → HasPoint P (zeroBox b i))
    (hterminal : ∀ b, terminalOK b = true → HasPoint P b → Q)
    (htighten : ∀ b i c r, tightenOK b i c r = true →
      HasPoint P b → HasPoint P (rightBox b i c))
    (es : List (Event n R)) (bs cs : List (Box n))
    (h : runEvents reject originOK terminalOK tightenOK es bs = some cs)
    (hp : ∃ b ∈ bs, HasPoint P b) :
    Q ∨ ∃ b ∈ cs, HasPoint P b := by
  induction es generalizing bs with
  | nil =>
    simp [runEvents] at h
    subst cs
    exact Or.inr hp
  | cons e es ih =>
    cases hs : step reject originOK terminalOK tightenOK e bs with
    | none => simp [runEvents,hs] at h
    | some ds =>
      have hh : runEvents reject originOK terminalOK tightenOK es ds = some cs := by
        simpa [runEvents,hs] using h
      rcases step_sound P Q reject originOK terminalOK tightenOK
        hreject horigin hterminal htighten e bs ds hs hp with hq | hd
      · exact Or.inl hq
      · exact ih ds hh hd

/-- Replay chunks may be checked independently against the exact
intermediate stack; there is no need to repeat the search. -/
theorem runEvents_append {n : ℕ} {R : Type}
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (a b : List (Event n R)) (bs cs ds : List (Box n))
    (ha : runEvents reject originOK terminalOK tightenOK a bs = some cs)
    (hb : runEvents reject originOK terminalOK tightenOK b cs = some ds) :
    runEvents reject originOK terminalOK tightenOK (a ++ b) bs = some ds := by
  induction a generalizing bs with
  | nil =>
    simp [runEvents] at ha
    subst bs
    simpa using hb
  | cons e a ih =>
    cases hs : step reject originOK terminalOK tightenOK e bs with
    | none => simp [runEvents,hs] at ha
    | some ts =>
      simp only [List.cons_append,runEvents,hs] at ha ⊢
      exact ih ts ha


/-! A streaming cover certificate retains accepted terminal boxes.
The pending stack and the terminal accumulator are separate: a terminal
cannot disappear, and accepted terminals are never processed again. -/

def coverStep {n : ℕ} {R : Type} (reject : Box n → R → Bool)
    (originOK : Box n → Fin n → Bool) (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (e : Event n R) (state : List (Box n) × List (Box n)) :
    Option (List (Box n) × List (Box n)) :=
  match e with
  | .terminal =>
    match state.1 with
    | [] => none
    | b :: bs => if terminalOK b then some (bs,b :: state.2) else none
  | e =>
    (step reject originOK terminalOK tightenOK e state.1).map
      (fun bs => (bs,state.2))


theorem coverStep_nonterminal {n : ℕ} {R : Type}
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (terminalOK : Box n → Bool) (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (e : Event n R) (hne : e ≠ .terminal) (bs ts : List (Box n)) :
    coverStep reject originOK terminalOK tightenOK e (bs,ts) =
      (step reject originOK (fun _ => false) tightenOK e bs).map
        (fun cs => (cs,ts)) := by
  cases bs <;> cases e <;> simp_all [coverStep,step]

/-- Every accepted cover event preserves existence in the union of
the pending and already accepted boxes. -/
theorem coverStep_sound {n : ℕ} {R : Type}
    (P : (Fin n → ℝ) → Prop)
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (terminalOK : Box n → Bool) (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (hreject : ∀ b r, reject b r = true → ¬ HasPoint P b)
    (horigin : ∀ b i, originOK b i = true → HasPoint P b → HasPoint P (zeroBox b i))
    (htighten : ∀ b i c r, tightenOK b i c r = true →
      HasPoint P b → HasPoint P (rightBox b i c))
    (e : Event n R) (s t : List (Box n) × List (Box n))
    (h : coverStep reject originOK terminalOK tightenOK e s = some t)
    (hp : ∃ b ∈ s.1 ++ s.2, HasPoint P b) :
    ∃ b ∈ t.1 ++ t.2, HasPoint P b := by
  rcases s with ⟨bs,ts⟩
  rcases t with ⟨cs,us⟩
  by_cases he : e = .terminal
  · subst e
    cases bs with
    | nil => simp [coverStep] at h
    | cons b bs =>
      by_cases ht : terminalOK b = true
      · simp [coverStep,ht] at h
        obtain ⟨he₁,he₂⟩ := h
        subst cs
        subst us
        obtain ⟨d,hd,hp⟩ := hp
        refine ⟨d,?_,hp⟩
        simpa [List.mem_append,List.mem_cons,or_assoc,or_left_comm,or_comm] using hd
      · simp [coverStep,ht] at h
  · rw [coverStep_nonterminal reject originOK terminalOK tightenOK e he bs ts] at h
    cases hs : step reject originOK (fun _ => false) tightenOK e bs with
    | none => simp [hs] at h
    | some ds =>
      simp [hs] at h
      obtain ⟨he₁,he₂⟩ := h
      subst cs
      subst us
      obtain ⟨d,hd,hp⟩ := hp
      rcases List.mem_append.mp hd with hd | hd
      · rcases step_sound P False reject originOK (fun _ => false) tightenOK
          hreject horigin (by intro b hb; simp at hb) htighten e bs ds hs
          ⟨d,hd,hp⟩ with hf | he
        · contradiction
        · obtain ⟨b,hb,hp⟩ := he
          exact ⟨b,List.mem_append_left _ hb,hp⟩
      · exact ⟨d,List.mem_append_right _ hd,hp⟩

/-- Tail-recursive streaming replay with an explicit terminal accumulator. -/
def runCover {n : ℕ} {R : Type} (reject : Box n → R → Bool)
    (originOK : Box n → Fin n → Bool) (terminalOK : Box n → Bool)
    (tightenOK : Box n → Fin n → ℤ → R → Bool) :
    List (Event n R) → (List (Box n) × List (Box n)) →
      Option (List (Box n) × List (Box n))
  | [], s => some s
  | e :: es, s =>
    match coverStep reject originOK terminalOK tightenOK e s with
    | none => none
    | some t => runCover reject originOK terminalOK tightenOK es t

theorem runCover_sound {n : ℕ} {R : Type}
    (P : (Fin n → ℝ) → Prop)
    (reject : Box n → R → Bool) (originOK : Box n → Fin n → Bool)
    (terminalOK : Box n → Bool) (tightenOK : Box n → Fin n → ℤ → R → Bool)
    (hreject : ∀ b r, reject b r = true → ¬ HasPoint P b)
    (horigin : ∀ b i, originOK b i = true → HasPoint P b → HasPoint P (zeroBox b i))
    (htighten : ∀ b i c r, tightenOK b i c r = true →
      HasPoint P b → HasPoint P (rightBox b i c))
    (es : List (Event n R)) (s t : List (Box n) × List (Box n))
    (h : runCover reject originOK terminalOK tightenOK es s = some t)
    (hp : ∃ b ∈ s.1 ++ s.2, HasPoint P b) :
    ∃ b ∈ t.1 ++ t.2, HasPoint P b := by
  induction es generalizing s with
  | nil =>
    simp [runCover] at h
    subst t
    exact hp
  | cons e es ih =>
    cases hs : coverStep reject originOK terminalOK tightenOK e s with
    | none => simp [runCover,hs] at h
    | some u =>
      have hh : runCover reject originOK terminalOK tightenOK es u = some t := by
        simpa [runCover,hs] using h
      exact ih u hh (coverStep_sound P reject originOK terminalOK tightenOK
        hreject horigin htighten e s u hs hp)

#print axioms coverStep_sound
#print axioms runCover_sound

#print axioms step_sound
#print axioms runEvents_sound
#print axioms runEvents_append

#print axioms frontier_sound

#print axioms verify_sound
#print axioms excluded
#print axioms tighten_triangle

end CirclePacking21.Replay
