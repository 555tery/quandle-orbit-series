import CirclePacking21Replay
import CirclePacking21Trace
import CirclePacking21Composition

/-! Concrete rule dispatch for the archived integer-grid search. A
certificate names the discarded region and its reason, never a success
counter. A parent graph bound can be supplied as a checked path. -/
namespace CirclePacking21.ReplayRules

open CirclePacking21.Global CirclePacking21.Propagation CirclePacking21.Replay
open scoped BigOperators

structure Params (n : ℕ) where
  H : ℤ → ℤ
  D : ℤ → ℤ → ℤ
  C : Fin n → Fin n → ℕ
  alpha : ℤ
  tau : ℤ
  pairMin : ℤ
  m : ℕ
  radGrid : ℕ → ℤ
  moment : ℕ → ℤ

/-- Exact translation of the original Python expression
sum(c[(i+t)%k] for t in range((j-i)%k)).
Natural indices use (j+k-i)%k to implement the same nonnegative
remainder when the arc crosses the cyclic cut. -/
def cyclicCount (c : List ℕ) (i j : ℕ) : ℕ :=
  ((List.range ((j+c.length-i)%c.length)).map
    (fun t => c.getD ((i+t)%c.length) 0)).sum

/-- Check the input composition and all directed counts against the
original search formula, independently of the supplied matrix. -/
def profileOK {n : ℕ} (c : List ℕ) (p : Params n) : Prop :=
  c.length = n ∧ c.sum = p.m ∧ n+p.m = 21 ∧
  CirclePacking21.Composition.canonicalWord c = true ∧
  8 ≤ p.m ∧ p.m ≤ 13 ∧
  ∀ i j : Fin n, p.C i j = cyclicCount c i.val j.val

instance {n : ℕ} (c : List ℕ) (p : Params n) : Decidable (profileOK c p) := by
  unfold profileOK
  infer_instance


/-- The prefix and wall-index construction in audit_cyclic_layouts.py. -/
def before (c : List ℕ) (i : ℕ) : ℕ := (c.take i).sum

def coreAt (c : List ℕ) (i : ℕ) : ℕ := i + before c i

def wallPositions (c : List ℕ) : List ℕ :=
  (List.range c.length).flatMap fun i =>
    (List.range (c.getD i 0)).map fun j => coreAt c i + 1 + j

def wallAt (c : List ℕ) (j : ℕ) : ℕ :=
  (wallPositions c).getD (j % c.sum) 0 +
    (c.length+c.sum)*(j / c.sum)

def arcWallAt (c : List ℕ) (i j : ℕ) : ℕ :=
  wallAt c (before c i+j)

/-- Finite checks of the actual integer layout. All quantified
indices are finite, so the certificate is checked by the kernel.
The geometric chain construction consumes these exact fields. -/
def layoutOK {n : ℕ} (c : List ℕ) (p : Params n) : Prop :=
  c.length = n ∧ c.sum = p.m ∧ 0 < p.m ∧
  (wallPositions c).length = p.m ∧
  (∀ i : Fin n, coreAt c i.val < n+p.m) ∧
  (∀ i j : Fin n, i < j → coreAt c i.val < coreAt c j.val) ∧
  (∀ j : Fin p.m, (wallPositions c).getD j.val 0 < n+p.m) ∧
  (∀ i j : Fin p.m, i < j →
    (wallPositions c).getD i.val 0 < (wallPositions c).getD j.val 0) ∧
  (∀ i j : Fin n, i ≠ j → p.C i j ≠ 0 →
    coreAt c i.val < arcWallAt c i.val 0 ∧
    arcWallAt c i.val (p.C i j-1) <
      coreAt c j.val+(if j < i then n+p.m else 0) ∧
    (∀ k : Fin (p.C i j-1),
      arcWallAt c i.val k.val < arcWallAt c i.val (k.val+1))) ∧
  (∀ i : Fin n,
    coreAt c i.val < arcWallAt c i.val 0 ∧
    arcWallAt c i.val (p.m-1) < coreAt c i.val+(n+p.m) ∧
    (∀ k : Fin (p.m-1),
      arcWallAt c i.val k.val < arcWallAt c i.val (k.val+1)))

instance {n : ℕ} (c : List ℕ) (p : Params n) : Decidable (layoutOK c p) := by
  unfold layoutOK
  infer_instance

def pairLower {n : ℕ} (p : Params n) (b : Box n) (i j : Fin n) : ℤ :=
  min (min (p.D (b.lo i) (b.lo j)) (p.D (b.lo i) (b.hi j)))
      (min (p.D (b.hi i) (b.lo j)) (p.D (b.hi i) (b.hi j)))

def weights {n : ℕ} (p : Params n) (b : Box n) : Weights n := fun i j =>
  if i = j then 0 else
    CirclePacking21.Geometry.arcWeight (pairLower p b i j)
      (p.H (b.lo i)) (p.H (b.lo j)) p.alpha p.tau
      (p.C i j) (decide (j < i))

def Subbox {n : ℕ} (child parent : Box n) : Prop :=
  ∀ i, parent.lo i ≤ child.lo i ∧ child.hi i ≤ parent.hi i

instance {n : ℕ} (b c : Box n) : Decidable (Subbox b c) := by
  unfold Subbox
  infer_instance

theorem subbox_sound {n : ℕ} (b c : Box n) (x : Fin n → ℝ)
    (h : Subbox b c) (hx : InBox b x) : InBox c x := by
  intro i
  exact ⟨(show (c.lo i:ℝ) ≤ b.lo i by exact_mod_cast (h i).1).trans (hx i).1,
    (hx i).2.trans (show (b.hi i:ℝ) ≤ c.hi i by exact_mod_cast (h i).2)⟩

noncomputable def arc {n : ℕ} (t : Fin n → ℝ) (T : ℝ) (i j : Fin n) : ℝ :=
  t j-t i+(if j < i then T else 0)

/-- Exact interface to the original geometric and rounding lemmas.
It is a hypothesis of the checker soundness theorem, not an axiom.
A common t and wall-angle vector v must serve every subbox of x. -/
structure Necessary {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop) : Prop where
  nonneg : ∀ x, P x → ∀ i, 0 ≤ x i
  triangle : ∀ x, P x → ∀ i j, i ≠ j →
    ((p.pairMin-1:ℤ):ℝ) < x i+x j
  prefixRadius : ∀ x, P x → ∀ s : Finset (Fin n), s.Nonempty →
    ∃ i ∈ s, ((p.radGrid s.card-1:ℤ):ℝ) < x i
  prefixMoment : ∀ x, P x → ∀ s : Finset (Fin n),
    ((p.moment s.card-1:ℤ):ℝ) < ∑ i ∈ s, (x i)^2
  origin : ∀ x, P x → ∀ i, (∀ j, j ≠ i → (p.pairMin:ℝ) ≤ x j) →
    P (Function.update x i 0)
  angles : ∀ x, P x → ∃ t v : Fin n → ℝ, ∃ T : ℝ,
    T ≤ (p.tau:ℝ) ∧ (p.m:ℝ)*(p.alpha:ℝ) ≤ T ∧
    (∀ i, 2*v i+((p.m-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ T) ∧
    (∀ i j, i ≠ j → p.C i j ≠ 0 →
      v i+v j+((p.C i j-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ arc t T i j) ∧
    (∀ b, InBox b x →
      Respects (weights p b) t ∧
      (∀ i, (p.H (b.lo i):ℝ) ≤ v i) ∧
      (∀ i j, i ≠ j →
        (pairLower p b i j:ℝ) ≤ arc t T i j ∧
        (pairLower p b i j:ℝ) ≤ T-arc t T i j))

/-- Relaxing the wall counts preserves every necessary condition of
the replay, provided the common wall-angle coefficient is nonnegative.
The origin rule retains the original predicate P, rather than assuming
that an arbitrary submatrix is itself realizable by a cyclic word. -/
theorem necessary_weaken_counts {n : ℕ} (p : Params n)
    (C : Fin n → Fin n → ℕ) (P : (Fin n → ℝ) → Prop)
    (hC : ∀ i j, p.C i j ≤ C i j) (ha : 0 ≤ p.alpha)
    (h : Necessary {p with C := C} P) : Necessary p P := by
  refine ⟨h.nonneg,h.triangle,h.prefixRadius,h.prefixMoment,h.origin,?_⟩
  intro x hx
  obtain ⟨t,v,T,hT,hm,hfull,hchain,hboxes⟩ := h.angles x hx
  have hc (i j : Fin n) (hne : i ≠ j) (hn : p.C i j ≠ 0) :
      v i+v j+((p.C i j-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ arc t T i j := by
    have hn' : C i j ≠ 0 := by have hh := hC i j; omega
    have hh := hchain i j hne hn'
    change v i+v j+((C i j-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ arc t T i j at hh
    have hs : p.C i j-1 ≤ C i j-1 := Nat.sub_le_sub_right (hC i j) 1
    have hs' : ((p.C i j-1:ℕ):ℝ) ≤ ((C i j-1:ℕ):ℝ) := by exact_mod_cast hs
    have ha' : (0:ℝ) ≤ p.alpha := by exact_mod_cast ha
    linarith [mul_le_mul_of_nonneg_right hs' ha']
  refine ⟨t,v,T,hT,hm,hfull,hc,?_⟩
  intro b hb
  obtain ⟨_,hv,hp⟩ := hboxes b hb
  have hv' : ∀ i, (p.H (b.lo i):ℝ) ≤ v i := hv
  have hp' : ∀ i j, i ≠ j →
      (pairLower p b i j:ℝ) ≤ arc t T i j ∧
      (pairLower p b i j:ℝ) ≤ T-arc t T i j := hp
  refine ⟨?_,hv',hp'⟩
  intro i j
  by_cases he : i = j
  · subst j
    simp [weights]
  · unfold weights
    rw [if_neg he]
    apply CirclePacking21.Geometry.arcWeight_sound (pairLower p b i j)
      (p.H (b.lo i)) (p.H (b.lo j)) p.alpha p.tau (p.C i j)
      (decide (j < i)) (t i) (t j) T hT
    · have hh := (hp' i j he).1
      by_cases hw : j < i <;> simpa [arc,hw] using hh
    · intro hn
      have hh := hc i j he hn
      have hi := hv' i
      have hj := hv' j
      by_cases hw : j < i <;> simp [arc,hw] at hh ⊢ <;> linarith

#print axioms necessary_weaken_counts

inductive Rule (n : ℕ) where
  | empty (i : Fin n)
  | triangle (i j : Fin n)
  | prefixRadius (s : Finset (Fin n))
  | prefixMoment (s : Finset (Fin n))
  | outer
  | wall (i : Fin n)
  | cycle (a : Fin n) (path : List (Fin n))
  | halfPair (parent : Box n) (i j : Fin n)
      (forward : Bool) (path : List (Fin n))
  | halfWall (parent : Box n) (i j : Fin n) (first : Bool)
      (path : List (Fin n))

/-- The path from j to i certifies an upper bound on the oriented arc.
The path from i to j certifies an upper bound on its complement. -/
def upperPath {n : ℕ} (p : Params n) (b : Box n)
    (i j : Fin n) (path : List (Fin n)) : ℤ :=
  -CirclePacking21.Trace.weight (weights p b) j path+wrap i j p.tau

def compPath {n : ℕ} (p : Params n) (b : Box n)
    (i j : Fin n) (path : List (Fin n)) : ℤ :=
  p.tau-CirclePacking21.Trace.weight (weights p b) i path-wrap i j p.tau

def check {n : ℕ} (p : Params n) (b : Box n) : Rule n → Bool
  | .empty i => decide (b.hi i < b.lo i)
  | .triangle i j => decide (i ≠ j ∧ b.hi i+b.hi j < p.pairMin)
  | .prefixRadius s => decide (s.Nonempty ∧ ∀ i ∈ s, b.hi i < p.radGrid s.card)
  | .prefixMoment s => decide ((∑ i ∈ s, (b.hi i)^2) < p.moment s.card)
  | .outer => decide ((p.m:ℤ)*p.alpha > p.tau)
  | .wall i => decide (2*p.H (b.lo i)+((p.m-1:ℕ):ℤ)*p.alpha > p.tau)
  | .cycle a path => CirclePacking21.Trace.cycleOK (weights p b) a path
  | .halfPair par i j f path => decide (Subbox b par ∧ i ≠ j ∧
      (if f then CirclePacking21.Trace.endpoint j path = i ∧
        upperPath p par i j path < pairLower p b i j
      else CirclePacking21.Trace.endpoint i path = j ∧
        compPath p par i j path < pairLower p b i j))
  | .halfWall par i j f path => decide (Subbox b par ∧ i ≠ j ∧
      p.C i j ≠ 0 ∧ CirclePacking21.Trace.endpoint j path = i ∧
      upperPath p par i j path <
        p.H (b.lo (if f then i else j))+
        p.H (par.lo (if f then j else i))+((p.C i j-1:ℕ):ℤ)*p.alpha)

def originOK {n : ℕ} (p : Params n) (b : Box n) (i : Fin n) : Bool :=
  decide (∀ j, j ≠ i → p.pairMin ≤ b.lo j)

def tightenOK {n : ℕ} (p : Params n) (b : Box n) (i : Fin n)
    (c : ℤ) : Rule n → Bool
  | .triangle a j => decide (a = i ∧ i ≠ j ∧ c ≤ p.pairMin-1-b.hi j)
  | _ => false

theorem upperPath_sound {n : ℕ} (p : Params n) (b : Box n) (t : Fin n → ℝ)
    (T : ℝ) (hT : T ≤ p.tau) (ht : Respects (weights p b) t)
    (i j : Fin n) (path : List (Fin n))
    (h : CirclePacking21.Trace.endpoint j path = i) :
    arc t T i j ≤ (upperPath p b i j path:ℝ) := by
  have hp := CirclePacking21.Trace.weight_le (weights p b) t ht j path
  rw [h] at hp
  by_cases hw : j < i <;> simp [arc,upperPath,wrap,hw] <;> push_cast <;> linarith

theorem compPath_sound {n : ℕ} (p : Params n) (b : Box n) (t : Fin n → ℝ)
    (T : ℝ) (hT : T ≤ p.tau) (ht : Respects (weights p b) t)
    (i j : Fin n) (path : List (Fin n))
    (h : CirclePacking21.Trace.endpoint i path = j) :
    T-arc t T i j ≤ (compPath p b i j path:ℝ) := by
  have hp := CirclePacking21.Trace.weight_le (weights p b) t ht i path
  rw [h] at hp
  by_cases hw : j < i <;> simp [arc,compPath,wrap,hw] <;> push_cast <;> linarith

theorem check_sound {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (b : Box n) (r : Rule n)
    (hc : check p b r = true) : ¬ HasPoint P b := by
  rintro ⟨x,hx,hP⟩
  cases r with
  | empty i =>
    exact empty_reject P b i (of_decide_eq_true hc) ⟨x,hx,hP⟩
  | triangle i j =>
    obtain ⟨hne,hbad⟩ : i ≠ j ∧ b.hi i+b.hi j < p.pairMin :=
      of_decide_eq_true hc
    have h := N.triangle x hP i j hne
    have h' : (b.hi i:ℝ)+(b.hi j:ℝ) ≤ ((p.pairMin-1:ℤ):ℝ) :=
      by exact_mod_cast (show b.hi i+b.hi j ≤ p.pairMin-1 by omega)
    linarith [(hx i).2,(hx j).2]
  | prefixRadius s =>
    obtain ⟨hne,hbad⟩ : s.Nonempty ∧ ∀ i ∈ s, b.hi i < p.radGrid s.card :=
      of_decide_eq_true hc
    obtain ⟨i,hi,h⟩ := N.prefixRadius x hP s hne
    have h' : (b.hi i:ℝ) ≤ ((p.radGrid s.card-1:ℤ):ℝ) :=
      by exact_mod_cast (show b.hi i ≤ p.radGrid s.card-1 by have hh := hbad i hi; omega)
    linarith [(hx i).2]
  | prefixMoment s =>
    have hbad : (∑ i ∈ s, (b.hi i)^2) < p.moment s.card := of_decide_eq_true hc
    have hh : (∑ i ∈ s, (x i)^2) ≤ ∑ i ∈ s, (b.hi i:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h0 := N.nonneg x hP i
      have hu := (hx i).2
      have hu0 := h0.trans hu
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (add_nonneg hu0 h0)]
    have h' : (∑ i ∈ s, (b.hi i:ℝ)^2) ≤ ((p.moment s.card-1:ℤ):ℝ) :=
      by exact_mod_cast (show (∑ i ∈ s, (b.hi i)^2) ≤ p.moment s.card-1 by omega)
    linarith [N.prefixMoment x hP s]
  | outer =>
    have hbad : (p.tau:ℝ) < (p.m:ℝ)*(p.alpha:ℝ) := by
      exact_mod_cast (show (p.m:ℤ)*p.alpha > p.tau from of_decide_eq_true hc)
    obtain ⟨t,v,T,hT,hm,_⟩ := N.angles x hP
    linarith
  | wall i =>
    have hbad : p.tau < 2*p.H (b.lo i)+((p.m-1:ℕ):ℤ)*p.alpha :=
      of_decide_eq_true hc
    obtain ⟨t,v,T,hT,hm,hfull,hchain,hboxes⟩ := N.angles x hP
    exact fullTurn_reject (p.H (b.lo i)) p.alpha p.tau p.m (v i) T
      ((hboxes b hx).2.1 i) hT (hfull i) hbad
  | cycle a path =>
    obtain ⟨t,v,T,hT,hm,hfull,hchain,hboxes⟩ := N.angles x hP
    exact CirclePacking21.Trace.cycleOK_sound _ _ _ hc ⟨t,(hboxes b hx).1⟩
  | halfPair par i j f path =>
    have hcheck : Subbox b par ∧ i ≠ j ∧
      (if f then CirclePacking21.Trace.endpoint j path = i ∧
        upperPath p par i j path < pairLower p b i j
      else CirclePacking21.Trace.endpoint i path = j ∧
        compPath p par i j path < pairLower p b i j) := of_decide_eq_true hc
    obtain ⟨hsub,hne,hp⟩ := hcheck
    obtain ⟨t,v,T,hT,hm,hfull,hchain,hboxes⟩ := N.angles x hP
    have hW := (hboxes par (subbox_sound b par x hsub hx)).1
    obtain ⟨h1,h2⟩ := (hboxes b hx).2.2 i j hne
    cases f with
    | false =>
      obtain ⟨he,hbad⟩ := hp
      have hu := compPath_sound p par t T hT hW i j path he
      have hh : (compPath p par i j path:ℝ) < pairLower p b i j := by exact_mod_cast hbad
      linarith
    | true =>
      obtain ⟨he,hbad⟩ := hp
      have hu := upperPath_sound p par t T hT hW i j path he
      have hh : (upperPath p par i j path:ℝ) < pairLower p b i j := by exact_mod_cast hbad
      linarith
  | halfWall par i j f path =>
    obtain ⟨hsub,hne,hC,he,hbad⟩ : Subbox b par ∧ i ≠ j ∧
      p.C i j ≠ 0 ∧ CirclePacking21.Trace.endpoint j path = i ∧
      upperPath p par i j path <
        p.H (b.lo (if f then i else j))+
        p.H (par.lo (if f then j else i))+((p.C i j-1:ℕ):ℤ)*p.alpha :=
      of_decide_eq_true hc
    obtain ⟨t,v,T,hT,hm,hfull,hchain,hboxes⟩ := N.angles x hP
    have hpar := hboxes par (subbox_sound b par x hsub hx)
    have hch := hchain i j hne hC
    have hu := upperPath_sound p par t T hT hpar.1 i j path he
    have hh : (upperPath p par i j path:ℝ) <
      (p.H (b.lo (if f then i else j)):ℝ)+
      (p.H (par.lo (if f then j else i)):ℝ)+
      ((p.C i j-1:ℕ):ℝ)*(p.alpha:ℝ) := by exact_mod_cast hbad
    have hl := (hboxes b hx).2.1 (if f then i else j)
    have hr := hpar.2.1 (if f then j else i)
    cases f <;> simp at hh hl hr <;> linarith

theorem origin_sound {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (b : Box n) (i : Fin n)
    (hc : originOK p b i = true) : HasPoint P b → HasPoint P (zeroBox b i) := by
  have h : ∀ j, j ≠ i → p.pairMin ≤ b.lo j := of_decide_eq_true hc
  apply origin_existence P b i
  intro x hx hp
  apply N.origin x hp i
  intro j hj
  exact (show (p.pairMin:ℝ) ≤ b.lo j by exact_mod_cast h j hj).trans (hx j).1

theorem tighten_sound {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (b : Box n) (i : Fin n) (c : ℤ) (r : Rule n)
    (hc : tightenOK p b i c r = true) :
    HasPoint P b → HasPoint P (rightBox b i c) := by
  cases r <;> try simp [tightenOK] at hc
  case triangle a j =>
    obtain ⟨he,hne,hc'⟩ : a = i ∧ i ≠ j ∧ c ≤ p.pairMin-1-b.hi j :=
      hc
    exact tighten_triangle P b i j p.pairMin c hne
      (fun x hp => (N.triangle x hp i j hne).le) hc'

theorem exclusion {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (tr : Replay.Tree n (Rule n)) (b : Box n)
    (hc : Replay.verify (check p) (originOK p) (fun _ => false) (tightenOK p) tr b = true) :
    ¬ HasPoint P b :=
  Replay.excluded P (check p) (originOK p) (tightenOK p)
    (check_sound p P N) (origin_sound p P N) (tighten_sound p P N) tr b hc


/-- Terminal boxes in the last-profile cover must explicitly contain
a fixed origin coordinate. This is not an exclusion rule. -/
def originTerminal {n : ℕ} (b : Box n) : Bool :=
  decide (∃ i : Fin n, b.lo i = 0 ∧ b.hi i = 0)

theorem originTerminal_sound {n : ℕ} (b : Box n) (x : Fin n → ℝ)
    (ht : originTerminal b = true) (hx : InBox b x) :
    ∃ i : Fin n, x i = 0 := by
  have h : ∃ i : Fin n, b.lo i = 0 ∧ b.hi i = 0 := of_decide_eq_true ht
  obtain ⟨i,hl,hu⟩ := h
  obtain ⟨hlo,hhi⟩ := hx i
  rw [hl] at hlo
  rw [hu] at hhi
  exact ⟨i,by push_cast at hlo hhi; linarith⟩

/-- The last-profile replay produces a feasible point in one of its
explicit terminal boxes, with an origin coordinate certified in Lean. -/
theorem origin_cover {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (tr : Replay.Tree n (Rule n)) (b : Box n)
    (hc : Replay.verify (check p) (originOK p) originTerminal
      (tightenOK p) tr b = true)
    (hp : HasPoint P b) :
    ∃ d ∈ Replay.frontier tr b, ∃ x, InBox d x ∧ P x ∧
      (∃ i : Fin n, x i = 0) := by
  obtain ⟨d,hd,hP,hT⟩ := Replay.frontier_sound P (check p)
    (originOK p) originTerminal (tightenOK p) (check_sound p P N)
    (origin_sound p P N) (tighten_sound p P N) tr b hc hp
  obtain ⟨x,hx,hxP⟩ := hP
  exact ⟨d,hd,x,hx,hxP,originTerminal_sound d x hT hx⟩


/-- A terminal in a partial tree is not accepted on its own: it must
be contained in a box for which another checked chunk proves exclusion. -/
def chunkTerminal {n : ℕ} (closed : List (Box n)) (b : Box n) : Bool :=
  closed.any (fun d => decide (Subbox b d))

theorem chunkTerminal_sound {n : ℕ} (P : (Fin n → ℝ) → Prop)
    (closed : List (Box n)) (hclosed : ∀ d ∈ closed, ¬ HasPoint P d)
    (b : Box n) (h : chunkTerminal closed b = true) : ¬ HasPoint P b := by
  obtain ⟨d,hd,hsub⟩ := List.any_eq_true.mp h
  rintro ⟨x,hx,hp⟩
  exact hclosed d hd ⟨x,subbox_sound b d x (of_decide_eq_true hsub) hx,hp⟩

/-- Compose independently checked subtrees. This permits the original
large trace to be split into small kernel reductions. Every terminal
must be justified by an actual child proof; a budget exhaustion cannot
be accepted as a terminal. -/
theorem chunk_exclusion {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (closed : List (Box n))
    (hclosed : ∀ d ∈ closed, ¬ HasPoint P d)
    (tr : Replay.Tree n (Rule n)) (b : Box n)
    (hc : Replay.verify (check p) (originOK p) (chunkTerminal closed)
      (tightenOK p) tr b = true) : ¬ HasPoint P b := by
  intro hp
  exact Replay.verify_sound P False (check p) (originOK p) (chunkTerminal closed)
    (tightenOK p) (check_sound p P N) (origin_sound p P N)
    (fun d hd hP => chunkTerminal_sound P closed hclosed d hd hP)
    (tighten_sound p P N) tr b hc hp


/-- An empty pending stack after replay of the supplied events is
a formal exclusion. This is an arithmetic verifier, not a solver. -/
theorem stream_exclusion {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (es : List (Replay.Event n (Rule n))) (b : Box n)
    (hc : Replay.runEvents (check p) (originOK p) (fun _ => false)
      (tightenOK p) es [b] = some []) :
    ¬ HasPoint P b := by
  intro hp
  have h := Replay.runEvents_sound P False (check p) (originOK p)
    (fun _ => false) (tightenOK p) (check_sound p P N)
    (origin_sound p P N) (by intro d hd; simp at hd)
    (tighten_sound p P N) es [b] [] hc ⟨b,by simp,hp⟩
  rcases h with h | ⟨d,hd,_⟩
  · exact h
  · simp at hd


/-- Check a consecutive portion of the exported stream. The next
stack must itself be proved infeasible; no unprocessed box is dropped. -/
theorem stream_chunk_exclusion {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (es : List (Replay.Event n (Rule n)))
    (bs cs : List (Box n))
    (hc : Replay.runEvents (check p) (originOK p) (fun _ => false)
      (tightenOK p) es bs = some cs)
    (hn : ¬ ∃ d ∈ cs, HasPoint P d) :
    ¬ ∃ d ∈ bs, HasPoint P d := by
  intro hp
  rcases Replay.runEvents_sound P False (check p) (originOK p)
    (fun _ => false) (tightenOK p) (check_sound p P N)
    (origin_sound p P N) (by intro d hd; simp at hd)
    (tighten_sound p P N) es bs cs hc hp with hf | hs
  · exact hf
  · exact hn hs


/-- Each streaming chunk emits its own terminal list. The continuation
and every accepted terminal must imply the same final localization
statement Q. No cumulative list needs to be copied into later chunks. -/
theorem stream_chunk_cover {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (Q : Prop) (N : Necessary p P) (es : List (Replay.Event n (Rule n)))
    (bs cs ts : List (Box n))
    (hc : Replay.runCover (check p) (originOK p) originTerminal
      (tightenOK p) es (bs,[]) = some (cs,ts))
    (hn : (∃ d ∈ cs, HasPoint P d) → Q)
    (ht : ∀ d ∈ ts, HasPoint P d → Q)
    (hp : ∃ d ∈ bs, HasPoint P d) : Q := by
  have hstart : ∃ d ∈ (bs,([] : List (Box n))).1 ++
      (bs,([] : List (Box n))).2, HasPoint P d := by simpa using hp
  obtain ⟨d,hd,hp'⟩ := Replay.runCover_sound P (check p) (originOK p)
    originTerminal (tightenOK p) (check_sound p P N)
    (origin_sound p P N) (tighten_sound p P N)
    es (bs,[]) (cs,ts) hc hstart
  change d ∈ cs ++ ts at hd
  rcases List.mem_append.mp hd with hs | hs
  · exact hn ⟨d,hs,hp'⟩
  · exact ht d hs hp'

/-- For the original cover, the final theorem states existence in
an explicitly supplied list of accepted terminal boxes. -/
theorem stream_cover {n : ℕ} (p : Params n) (P : (Fin n → ℝ) → Prop)
    (N : Necessary p P) (es : List (Replay.Event n (Rule n)))
    (b : Box n) (ts : List (Box n))
    (hc : Replay.runCover (check p) (originOK p) originTerminal
      (tightenOK p) es ([b],[]) = some ([],ts))
    (hp : HasPoint P b) : ∃ d ∈ ts, HasPoint P d := by
  apply stream_chunk_cover p P _ N es [b] [] ts hc
  · rintro ⟨d,hd,_⟩
    simp at hd
  · intro d hd hp'
    exact ⟨d,hd,hp'⟩
  · exact ⟨b,by simp,hp⟩

#print axioms stream_chunk_cover
#print axioms stream_cover

#print axioms stream_chunk_exclusion

#print axioms stream_exclusion

#print axioms chunk_exclusion

#print axioms originTerminal_sound
#print axioms origin_cover

#print axioms check_sound
#print axioms exclusion

end CirclePacking21.ReplayRules
