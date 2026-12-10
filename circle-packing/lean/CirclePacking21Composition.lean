import Mathlib

/-! Complete enumeration of the weak gap compositions used in the
global layer proof. No assumption about counts or solver success. -/
namespace CirclePacking21.Composition

def words : ℕ → ℕ → List (List ℕ)
  | 0,m => if m = 0 then [[]] else []
  | k+1,m => (List.range (m+1)).flatMap fun a =>
      (words k (m-a)).map (List.cons a)

theorem mem_words {k m : ℕ} {w : List ℕ} :
    w ∈ words k m ↔ w.length = k ∧ w.sum = m := by
  induction k generalizing m w with
  | zero =>
    cases w with
    | nil => simp [words,eq_comm]
    | cons a v => simp [words]
  | succ k ih =>
    constructor
    · intro hw
      simp only [words,List.mem_flatMap,List.mem_range,List.mem_map] at hw
      obtain ⟨a,ha,v,hv,rfl⟩ := hw
      obtain ⟨hl,hs⟩ := ih.mp hv
      simp only [List.length_cons,List.sum_cons]
      omega
    · rintro ⟨hl,hs⟩
      cases w with
      | nil => simp at hl
      | cons a v =>
        simp only [List.length_cons,List.sum_cons] at hl hs
        simp only [words,List.mem_flatMap,List.mem_range,List.mem_map]
        refine ⟨a,by omega,v,ih.mpr ⟨by omega,by omega⟩,rfl⟩

/-- The finite list contains every possible cyclic gap word before taking
dihedral representatives. -/
theorem complete (w : List ℕ) (k m : ℕ)
    (hl : w.length = k) (hs : w.sum = m) : w ∈ words k m :=
  mem_words.mpr ⟨hl,hs⟩

/-- Numerical encoding of a cyclic word; the base is fixed within a
profile. Only a minimum, not uniqueness of the encoding, is needed for
the orbit representative theorem. -/
def code {n : ℕ} [NeZero n] (base : ℕ) (w : ZMod n → ℕ) : ℕ :=
  ∑ i : ZMod n, w i * base^i.val

def shift {n : ℕ} (s : ZMod n) (w : ZMod n → ℕ) : ZMod n → ℕ :=
  fun i => w (s+i)

def flip {n : ℕ} (s : ZMod n) (w : ZMod n → ℕ) : ZMod n → ℕ :=
  fun i => w (s-i)

def Canonical {n : ℕ} [NeZero n] (base : ℕ) (w : ZMod n → ℕ) : Prop :=
  ∀ s : ZMod n, code base w ≤ code base (shift s w) ∧
    code base w ≤ code base (flip s w)

theorem shift_shift {n : ℕ} (s t : ZMod n) (w : ZMod n → ℕ) :
    shift t (shift s w) = shift (s+t) w := by
  funext i
  simp [shift,add_assoc]

theorem shift_flip {n : ℕ} (s t : ZMod n) (w : ZMod n → ℕ) :
    shift t (flip s w) = flip (s-t) w := by
  funext i
  unfold shift flip
  congr 1
  abel

theorem flip_shift {n : ℕ} (s t : ZMod n) (w : ZMod n → ℕ) :
    flip t (shift s w) = flip (s+t) w := by
  funext i
  unfold shift flip
  congr 1
  abel

theorem flip_flip {n : ℕ} (s t : ZMod n) (w : ZMod n → ℕ) :
    flip t (flip s w) = shift (s-t) w := by
  funext i
  unfold shift flip
  congr 1
  abel

/-- Every cyclic word has a representative minimizing the encoding over
its rotation/reflection orbit. This is the abstract completeness argument
for dihedral reduction, separate from the finite exclusions. -/
theorem canonical_exists {n : ℕ} [NeZero n] (base : ℕ) (w : ZMod n → ℕ) :
    ∃ v : ZMod n → ℕ,
      (∃ s, v = shift s w ∨ v = flip s w) ∧ Canonical base v := by
  classical
  let S : Set ℕ := {a | ∃ s : ZMod n,
    a = code base (shift s w) ∨ a = code base (flip s w)}
  have hS : ∃ a, a ∈ S := ⟨code base (shift 0 w),0,Or.inl rfl⟩
  let a := Nat.find hS
  have ha : a ∈ S := Nat.find_spec hS
  have hm (s : ZMod n) :
      a ≤ code base (shift s w) ∧ a ≤ code base (flip s w) :=
    ⟨Nat.find_min' hS ⟨s,Or.inl rfl⟩,Nat.find_min' hS ⟨s,Or.inr rfl⟩⟩
  obtain ⟨s,hs | hs⟩ := ha
  · refine ⟨shift s w,⟨s,Or.inl rfl⟩,?_⟩
    intro t
    rw [shift_shift,flip_shift,← hs]
    exact ⟨(hm (s+t)).1,(hm (s+t)).2⟩
  · refine ⟨flip s w,⟨s,Or.inr rfl⟩,?_⟩
    intro t
    rw [shift_flip,flip_flip,← hs]
    exact ⟨(hm (s-t)).2,(hm (s-t)).1⟩


/-- The exact lexicographic comparison used by the archived Python
canonical(w), on lists of nonnegative gap counts. -/
def lexLE : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: u, b :: v => if a < b then true else if b < a then false else lexLE u v

theorem lexLE_refl (u : List ℕ) : lexLE u u = true := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [lexLE,ih]

theorem lexLE_total (u v : List ℕ) :
    lexLE u v = true ∨ lexLE v u = true := by
  induction u generalizing v with
  | nil => exact Or.inl rfl
  | cons a u ih =>
    cases v with
    | nil => exact Or.inr rfl
    | cons b v =>
      rcases lt_trichotomy a b with h|h|h
      · left
        simp [lexLE,h]
      · subst b
        simpa [lexLE] using ih v
      · right
        simp [lexLE,h]

theorem lexLE_trans (u v w : List ℕ)
    (hu : lexLE u v = true) (hv : lexLE v w = true) :
    lexLE u w = true := by
  induction u generalizing v w with
  | nil => rfl
  | cons a u ih =>
    cases v with
    | nil => simp [lexLE] at hu
    | cons b v =>
      cases w with
      | nil => simp [lexLE] at hv
      | cons c w =>
        have hab : a ≤ b := by
          by_contra! h
          simp [lexLE,h,not_lt.mpr h.le] at hu
        have hbc : b ≤ c := by
          by_contra! h
          simp [lexLE,h,not_lt.mpr h.le] at hv
        by_cases hac : a < c
        · simp [lexLE,hac]
        · have he : a = c := by omega
          have he' : b = a := by omega
          subst c
          subst b
          simp only [lexLE,lt_irrefl,if_false] at hu hv ⊢
          exact ih v w hu hv

/-- Python's v[i:]+v[:i], for every index in the word. -/
def rotateWord (v : List ℕ) (i : ℕ) : List ℕ :=
  v.drop i ++ v.take i

def orbitWords (w : List ℕ) : List (List ℕ) :=
  ([w,w.reverse]).flatMap fun v =>
    (List.range v.length).map (rotateWord v)

def canonicalWord (w : List ℕ) : Bool :=
  (orbitWords w).all (lexLE w)

theorem canonicalWord_sound (w v : List ℕ)
    (hw : canonicalWord w = true) (hv : v ∈ orbitWords w) :
    lexLE w v = true := by
  exact (List.all_eq_true.mp hw) v hv

/-- The finite filter is exactly the original Python enumeration:
no additional pruning predicate is introduced. -/
def canonicalWords (k m : ℕ) : List (List ℕ) :=
  (words k m).filter canonicalWord

theorem mem_canonicalWords {k m : ℕ} {w : List ℕ} :
    w ∈ canonicalWords k m ↔
      w.length = k ∧ w.sum = m ∧ canonicalWord w = true := by
  simp only [canonicalWords,List.mem_filter,mem_words]
  tauto

#print axioms lexLE_trans
#print axioms canonicalWord_sound
#print axioms mem_canonicalWords

#print axioms mem_words
#print axioms canonical_exists

end CirclePacking21.Composition
