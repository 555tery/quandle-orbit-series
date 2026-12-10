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


/-- The exact Python orbit is the union of two rotation orbits. -/
theorem mem_orbitWords {w v : List ℕ} (hw : 0 < w.length) :
    v ∈ orbitWords w ↔ List.IsRotated w v ∨ List.IsRotated w.reverse v := by
  constructor
  · intro h
    simp only [orbitWords,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
      or_false,List.mem_map,List.mem_range] at h
    obtain ⟨u,hu,i,hi,he⟩ := h
    have hr : u.rotate i = v := (List.rotate_eq_drop_append_take hi.le).trans he
    rcases hu with rfl | rfl
    · exact Or.inl ⟨i,hr⟩
    · exact Or.inr ⟨i,hr⟩
  · intro h
    have aux (u : List ℕ) (hu : u = w ∨ u = w.reverse)
        (hr : List.IsRotated u v) : v ∈ orbitWords w := by
      obtain ⟨i,hi⟩ := hr
      have hp : 0 < u.length := by rcases hu with rfl | rfl <;> simpa using hw
      simp only [orbitWords,List.mem_flatMap,List.mem_cons,List.not_mem_nil,
        or_false,List.mem_map,List.mem_range]
      refine ⟨u,hu,i%u.length,Nat.mod_lt _ hp,?_⟩
      unfold rotateWord
      rw [← List.rotate_eq_drop_append_take (Nat.mod_lt i hp).le,List.rotate_mod,hi]
    rcases h with h | h
    · exact aux w (Or.inl rfl) h
    · exact aux w.reverse (Or.inr rfl) h

theorem orbit_perm {w v : List ℕ} (hw : 0 < w.length)
    (hv : v ∈ orbitWords w) : v.Perm w := by
  rcases (mem_orbitWords hw).mp hv with h | h
  · exact h.perm.symm
  · exact h.perm.symm.trans (List.reverse_perm w)

theorem orbit_closed {w v u : List ℕ} (hw : 0 < w.length)
    (hv : v ∈ orbitWords w) (hu : u ∈ orbitWords v) : u ∈ orbitWords w := by
  have hvp : 0 < v.length := by rw [(orbit_perm hw hv).length_eq]; exact hw
  apply (mem_orbitWords hw).mpr
  rcases (mem_orbitWords hw).mp hv with h | h <;>
    rcases (mem_orbitWords hvp).mp hu with g | g
  · exact Or.inl (h.trans g)
  · exact Or.inr (h.reverse.trans g)
  · exact Or.inr (h.trans g)
  · exact Or.inl ((by simpa using h.reverse : List.IsRotated w v.reverse).trans g)

/-- A nonempty finite family of words has a lexicographic minimum. -/
theorem lex_minimum (xs : List (List ℕ)) (hn : xs ≠ []) :
    ∃ v ∈ xs, ∀ u ∈ xs, lexLE v u = true := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases h : xs = []
    · subst xs
      refine ⟨a,by simp,?_⟩
      intro u hu
      have he : u = a := by simpa using hu
      subst u
      exact lexLE_refl a
    · obtain ⟨v,hv,hm⟩ := ih h
      rcases lexLE_total a v with ha | ha
      · refine ⟨a,by simp,?_⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with he | hu
        · subst u
          exact lexLE_refl a
        · exact lexLE_trans a v u ha (hm u hu)
      · refine ⟨v,by simp [hv],?_⟩
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with he | hu
        · subst u
          exact ha
        · exact hm u hu

/-- Every physical gap word admits exactly the kind of canonical
representative used by the archived Python lexicographic filter. -/
theorem lex_canonical_exists {w : List ℕ} (hw : 0 < w.length) :
    ∃ v ∈ orbitWords w, canonicalWord v = true ∧ v.Perm w := by
  have hmem : w ∈ orbitWords w :=
    (mem_orbitWords hw).mpr (Or.inl (List.IsRotated.refl w))
  have hn : orbitWords w ≠ [] := by intro he; rw [he] at hmem; simp at hmem
  obtain ⟨v,hv,hm⟩ := lex_minimum (orbitWords w) hn
  refine ⟨v,hv,List.all_eq_true.mpr ?_,orbit_perm hw hv⟩
  intro u hu
  exact hm u (orbit_closed hw hv hu)

#print axioms lex_canonical_exists
#print axioms orbit_closed

/-- The finite filter is exactly the original Python enumeration:
no additional pruning predicate is introduced. -/
def canonicalWords (k m : ℕ) : List (List ℕ) :=
  (words k m).filter canonicalWord

theorem mem_canonicalWords {k m : ℕ} {w : List ℕ} :
    w ∈ canonicalWords k m ↔
      w.length = k ∧ w.sum = m ∧ canonicalWord w = true := by
  simp only [canonicalWords,List.mem_filter,mem_words]
  tauto



/-- Coverage of the original finite composition list modulo the
exact lexicographic canonicalization, including the same length and
wall count. This is independent of any search algorithm. -/
theorem canonicalWords_complete {k m : ℕ} (hk : 0 < k)
    {w : List ℕ} (hw : w ∈ words k m) :
    ∃ v ∈ canonicalWords k m, v ∈ orbitWords w := by
  obtain ⟨hl,hs⟩ := mem_words.mp hw
  obtain ⟨v,hv,hc,hp⟩ := lex_canonical_exists (by rw [hl]; exact hk)
  refine ⟨v,mem_canonicalWords.mpr ⟨hp.length_eq.trans hl,?_,hc⟩,hv⟩
  exact hp.sum_eq.trans hs

/-- A dihedrally invariant mathematical predicate need be verified only
on canonical words. This theorem supplies the coverage bridge; the
invariance of the physical predicate is a separate geometric lemma. -/
theorem canonical_reduction {k m : ℕ} (hk : 0 < k)
    (Q : List ℕ → Prop)
    (htransport : ∀ w v, v ∈ orbitWords w → Q v → Q w)
    (hcheck : ∀ v ∈ canonicalWords k m, Q v)
    (w : List ℕ) (hw : w ∈ words k m) : Q w := by
  obtain ⟨v,hv,horbit⟩ := canonicalWords_complete hk hw
  exact htransport w v horbit (hcheck v hv)

#print axioms canonicalWords_complete
#print axioms canonical_reduction

/-- Partition the original enumeration by the first two gaps.
Each shard uses the same exhaustive weak-composition recursion, not
a new geometric pruning condition. -/
def canonicalShard (k m a b : ℕ) : List (List ℕ) :=
  if a+b ≤ m then
    ((words k (m-a-b)).map (fun u => a::b::u)).filter canonicalWord
  else []

theorem mem_canonicalShard {k m a b : ℕ} {u : List ℕ} :
    a::b::u ∈ canonicalShard k m a b ↔
      u.length = k ∧ a+b+u.sum = m ∧ canonicalWord (a::b::u) = true := by
  by_cases h : a+b ≤ m
  · simp only [canonicalShard,if_pos h,List.mem_filter,List.mem_map]
    constructor
    · rintro ⟨⟨v,hv,he⟩,hc⟩
      have huv : v = u := by simpa using he
      subst v
      obtain ⟨hl,hs⟩ := mem_words.mp hv
      exact ⟨hl,by omega,hc⟩
    · rintro ⟨hu,hs,hc⟩
      exact ⟨⟨u,mem_words.mpr ⟨hu,by omega⟩,rfl⟩,hc⟩
  · simp [canonicalShard,h]
    omega

/-- Every canonical word with at least two entries belongs to one of
these shards, so independent kernel checks of the shards suffice. -/
theorem shard_complete {k m : ℕ} {w : List ℕ}
    (hw : w ∈ canonicalWords (k+2) m) :
    ∃ a b : Fin (m+1), w ∈ canonicalShard k m a.val b.val := by
  obtain ⟨hl,hs,hc⟩ := mem_canonicalWords.mp hw
  cases w with
  | nil => simp at hl
  | cons a v =>
    cases v with
    | nil => simp at hl
    | cons b u =>
      simp only [List.length_cons,List.sum_cons] at hl hs
      refine ⟨⟨a,by omega⟩,⟨b,by omega⟩,?_⟩
      change a::b::u ∈ canonicalShard k m a b
      exact mem_canonicalShard.mpr ⟨by omega,by omega,hc⟩

/-- A separately generated manifest is accepted only if its actual
list is equal to the original canonical shard. The manifest is not
trusted as a completeness oracle. -/
def manifestOK (k m a b : ℕ) (archive : List (List ℕ)) : Bool :=
  decide (archive = canonicalShard k m a b)

theorem manifest_complete {k m a b : ℕ} (archive : List (List ℕ))
    (h : manifestOK k m a b archive = true) {w : List ℕ}
    (hw : w ∈ canonicalShard k m a b) : w ∈ archive := by
  have he : archive = canonicalShard k m a b := of_decide_eq_true h
  rw [he]
  exact hw

/-- Assemble shard proofs without trusting a count of processed
classes. Q will be the geometric exclusion or localization statement. -/
theorem all_shards {k m : ℕ} (Q : List ℕ → Prop)
    (archive : Fin (m+1) → Fin (m+1) → List (List ℕ))
    (hmanifest : ∀ a b, manifestOK k m a.val b.val (archive a b) = true)
    (hcert : ∀ a b w, w ∈ archive a b → Q w)
    (w : List ℕ) (hw : w ∈ canonicalWords (k+2) m) : Q w := by
  obtain ⟨a,b,hab⟩ := shard_complete hw
  exact hcert a b w (manifest_complete _ (hmanifest a b) hab)


/-- A shard is certified by a list of words carrying actual proofs
of Q. Merely listing an archived word cannot populate this list. -/
def certifiedWords (Q : List ℕ → Prop) (cs : List {w // Q w}) :
    List (List ℕ) := cs.map Subtype.val

theorem certifiedWords_sound {Q : List ℕ → Prop} (cs : List {w // Q w})
    {w : List ℕ} (hw : w ∈ certifiedWords Q cs) : Q w := by
  unfold certifiedWords at hw
  obtain ⟨c,_,hc⟩ := List.mem_map.mp hw
  rw [← hc]
  exact c.property

/-- This is the complete proof-composition interface for a batch:
the checked equality verifies coverage of the list of proved cases,
not a separately supplied list that might omit certificates. -/
theorem certified_shard {k m a b : ℕ} {Q : List ℕ → Prop}
    (cs : List {w // Q w})
    (hc : manifestOK k m a b (certifiedWords Q cs) = true)
    (w : List ℕ) (hw : w ∈ canonicalShard k m a b) : Q w :=
  certifiedWords_sound cs (manifest_complete _ hc hw)

#print axioms certified_shard

#print axioms shard_complete
#print axioms manifest_complete
#print axioms all_shards

#print axioms lexLE_trans
#print axioms canonicalWord_sound
#print axioms mem_canonicalWords

#print axioms mem_words
#print axioms canonical_exists

end CirclePacking21.Composition
