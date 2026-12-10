import CirclePacking21GeneralChains
import CirclePacking21NecessaryGeometry
import CirclePacking21Composition
import Mathlib.Data.Finset.Sort

/-! Original profile reduction. The wall upper bound uses the certified
alpha/tau inequalities. The only non-local dependency of the lower wall
count is the 14-disk lower bound, kept explicit. -/
namespace CirclePacking21.LayerCounts

open CirclePacking21.Geometry
open LeapsInBounds LeapsInBounds.CircleInCircle
open scoped BigOperators
set_option maxHeartbeats 0

local notation "B" => (CirclePacking21.Table.B : ℝ)
local notation "q" => (CirclePacking21.Table.q : ℝ)

/-- The outer-layer count is at most thirteen, independently of the
number or positions of the core disks. -/
theorem wall_card {L : ℕ} (p : GeneralChains.Order L)
    (s : Finset (Fin L)) (hr : ∀ i ∈ s, p.radius i.val = B) :
    s.card ≤ 13 := by
  classical
  by_contra! hbad
  let e := s.orderEmbOfFin (rfl : s.card = s.card)
  let w : Fin s.card → ℕ := fun i => (e i).val
  have hlt (i : Fin s.card) : w i < L := (e i).isLt
  have hmono : StrictMono w := by
    intro i j hij
    exact e.strictMono hij
  have hw (i : Fin s.card) : p.radius (w i) = B :=
    hr (e i) (Finset.orderEmbOfFin_mem s rfl i)
  obtain ⟨g,hg,hs⟩ := GeneralChains.outer_gaps p w (by omega) hlt hmono hw
  have hsum : (∑ _ : Fin s.card, (CoarseTable.angle 47477845 : ℝ)) ≤ ∑ i, g i :=
    Finset.sum_le_sum (fun i _ => Table.validAngle_sound _ _ _ _
      PruningGeometry.alpha_cert (hg i).1 (hg i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [CoarseTable.ang_cast] at hsum
  have h14 : (14:ℝ) ≤ (s.card:ℝ) := by exact_mod_cast (show 14 ≤ s.card by omega)
  have ht := PruningGeometry.tau_cert
  linarith

/-- A lower bound on the 14-disk problem suffices; the exact optimum
for that problem is not needed. The required threshold is 4.312. -/
theorem core_card {L : ℕ} (r t : Fin L → ℝ) (s : Finset (Fin L))
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ q)
    (hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i)))
    (h14 : LowerBound 14 (1+(3312:ℝ)/1000)) : s.card ≤ 13 := by
  classical
  by_contra! hbad
  let e := s.orderEmbOfFin (rfl : s.card = s.card)
  let f : Fin 14 → Fin L := fun i => e ⟨i.val,by have h := i.isLt; omega⟩
  have hmem (i : Fin 14) : f i ∈ s := by
    exact Finset.orderEmbOfFin_mem s rfl _
  have hinj : Function.Injective f := by
    intro i j h
    have h' := e.injective h
    apply Fin.ext
    exact congrArg (fun x : Fin s.card => x.val) h'
  let c : Fin 14 → Plane := fun i => NecessaryGeometry.point (r (f i)) (t (f i))
  have hq : 0 ≤ q := by norm_num [Table.q]
  have hp : IsPacking (1+q) c := by
    apply packing_of_coordinates (by linarith)
    · intro i
      change centerSq (NecessaryGeometry.point (r (f i)) (t (f i))) ≤ _
      rw [NecessaryGeometry.point_sq]
      have hi := hr (f i) (hmem i)
      nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (add_nonneg hq hi.1)]
    · intro i j hij
      change 4 ≤ distanceSq (NecessaryGeometry.point (r (f i)) (t (f i)))
        (NecessaryGeometry.point (r (f j)) (t (f j)))
      rw [NecessaryGeometry.point_dist]
      exact hsep (f i) (f j) (fun h => hij (hinj h))
  have h := h14 _ _ hp
  have hq' : q < (3312:ℝ)/1000 := by norm_num [Table.q]
  linarith

/-- The original six profiles are exhaustive as soon as the 14-disk
bound is established. No exclusion based on statistics is used. -/
theorem profiles (s : Finset (Fin 21))
    (hw : s.card ≤ 13) (hc : (sᶜ : Finset (Fin 21)).card ≤ 13) :
    8 ≤ s.card ∧ s.card ≤ 13 ∧
    8 ≤ (sᶜ : Finset (Fin 21)).card ∧ (sᶜ : Finset (Fin 21)).card ≤ 13 ∧
    s.card+(sᶜ : Finset (Fin 21)).card = 21 := by
  have h : (sᶜ : Finset (Fin 21)).card = 21-s.card := by
    simp [Finset.card_compl]
  omega

/-- General finite telescoping, stated over naturals to retain the
integer meaning of a number of intervening wall centers. -/
theorem sum_steps (f : ℕ → ℕ) (n : ℕ)
    (hf : ∀ i, i < n → f i ≤ f (i+1)) :
    (∑ i : Fin n, (f (i.val+1)-f i.val))+f 0 = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, (f (i.val+1)-f i.val))+
      (f (n+1)-f n)+f 0 = f (n+1)
    have h := ih (fun i hi => hf i (by omega))
    have hstep := hf n (by omega)
    omega

/-- Unroll the core positions through the next first core. -/
def nextCore {k : ℕ} (hk : 0 < k) (L : ℕ) (core : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h : i < k then core ⟨i,h⟩ else core ⟨0,hk⟩+L

theorem nextCore_step {k : ℕ} (hk : 0 < k) (L : ℕ) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core)
    (i : ℕ) (hi : i < k) :
    nextCore hk L core i < nextCore hk L core (i+1) := by
  by_cases h : i+1 < k
  · simp only [nextCore,dif_pos hi,dif_pos h]
    exact hm (by change i < i+1; omega)
  · simp only [nextCore,dif_pos hi,dif_neg h]
    have hh := hc ⟨i,hi⟩
    omega

def gaps {k : ℕ} (hk : 0 < k) (L : ℕ) (core : Fin k → ℕ) (i : Fin k) : ℕ :=
  nextCore hk L core (i.val+1)-nextCore hk L core i.val-1

/-- The gap counts sum to precisely L-k, including the cyclic gap
from the last core back to the first. -/
theorem gap_sum {k : ℕ} (hk : 0 < k) (L : ℕ) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core) :
    (∑ i : Fin k, gaps hk L core i)+k = L := by
  let f := nextCore hk L core
  have hs (i : ℕ) (hi : i < k) : f i < f (i+1) :=
    nextCore_step hk L core hc hm i hi
  have h := sum_steps f k (fun i hi => (hs i hi).le)
  have h0 : f 0 = core ⟨0,hk⟩ := by simp [f,nextCore,hk]
  have hk' : f k = core ⟨0,hk⟩+L := by simp [f,nextCore]
  have ht : (∑ i : Fin k, (f (i.val+1)-f i.val)) = L := by
    calc
      _ = f k-f 0 := by omega
      _ = L := by rw [hk',h0]; omega
  have he : (∑ i : Fin k, (gaps hk L core i+1)) =
      ∑ i : Fin k, (f (i.val+1)-f i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    have hstep := hs i.val i.isLt
    change f (i.val+1)-f i.val-1+1 = f (i.val+1)-f i.val
    omega
  calc
    _ = ∑ i : Fin k, (gaps hk L core i+1) := by simp [Finset.sum_add_distrib]
    _ = _ := he
    _ = L := ht

private theorem ofFn_sum {k : ℕ} (f : Fin k → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

/-- Every ordered collection of core positions gives one of the
original weak compositions, even if the first core is not at index 0. -/
theorem gap_word {k : ℕ} (hk : 0 < k) (L : ℕ) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core) :
    List.ofFn (gaps hk L core) ∈ Composition.words k (L-k) := by
  apply Composition.mem_words.mpr
  refine ⟨by simp,?_⟩
  rw [ofFn_sum]
  have h := gap_sum hk L core hc hm
  omega


/-- Every position strictly between two consecutive core positions is a
wall center, including the wrap-around gap. The hypothesis hw says that
the listed core indices exhaust the non-wall centers of the first turn. -/
theorem gap_positions_wall {k L : ℕ} (hk : 0 < k)
    (p : GeneralChains.Order L) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core)
    (hw : ∀ a : ℕ, a < L → (∀ j, core j ≠ a) → p.radius a = B)
    (i : Fin k) (a : ℕ)
    (ha : nextCore hk L core i.val < a)
    (hb : a < nextCore hk L core (i.val+1)) :
    p.radius a = B := by
  have hi := i.isLt
  simp only [nextCore,dif_pos hi] at ha
  change core i < a at ha
  by_cases hn : i.val+1 < k
  · simp only [nextCore,dif_pos hn] at hb
    have hcap := hc ⟨i.val+1,hn⟩
    apply hw a (by omega)
    intro j he
    by_cases hj : j ≤ i
    · have h := hm.monotone hj
      omega
    · have hj' : (⟨i.val+1,hn⟩ : Fin k) ≤ j := by
        change i.val+1 ≤ j.val
        have hh : i.val < j.val := lt_of_not_ge hj
        omega
      have h := hm.monotone hj'
      omega
  · simp only [nextCore,dif_neg hn] at hb
    by_cases hcap : a < L
    · apply hw a hcap
      intro j he
      have hj : j ≤ i := by
        change j.val ≤ i.val
        have hh := j.isLt
        omega
      have h := hm.monotone hj
      omega
    · have haL : a-L < L := by
        have h0 := hc ⟨0,hk⟩
        omega
      have hh : p.radius (a-L) = B := by
        apply hw (a-L) haL
        intro j he
        have hj : (⟨0,hk⟩ : Fin k) ≤ j := by
          change 0 ≤ j.val
          omega
        have h := hm.monotone hj
        omega
      have hp := p.radius_period (a-L) haL
      rw [show a-L+L = a by omega] at hp
      exact hp.trans hh

/-- Every enumerated gap offset denotes an actual wall center. No
per-composition or per-offset computational check is required. -/
theorem gap_wall_at {k L : ℕ} (hk : 0 < k)
    (p : GeneralChains.Order L) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core)
    (hw : ∀ a : ℕ, a < L → (∀ j, core j ≠ a) → p.radius a = B)
    (i : Fin k) (j : ℕ) (hj : j < gaps hk L core i) :
    p.radius (nextCore hk L core i.val+j+1) = B := by
  apply gap_positions_wall hk p core hc hm hw i
  · omega
  · unfold gaps at hj
    omega


/-- A nonempty gap gives a genuine geometric wall chain between its
two consecutive core centers, including the last-to-first chain. -/
theorem gap_chain {k L : ℕ} (hk : 0 < k)
    (p : GeneralChains.Order L) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core)
    (hw : ∀ a : ℕ, a < L → (∀ j, core j ≠ a) → p.radius a = B)
    (i : Fin k) (hg : 0 < gaps hk L core i) :
    Nonempty (Polar.WallChain
      (p.radius (nextCore hk L core i.val))
      (p.radius (nextCore hk L core (i.val+1)))
      (p.theta (nextCore hk L core (i.val+1)) -
        p.theta (nextCore hk L core i.val))
      (gaps hk L core i-1)) := by
  let a := nextCore hk L core i.val
  let b := nextCore hk L core (i.val+1)
  let g := gaps hk L core i
  let w : ℕ → ℕ := fun j => a+j+1
  have hdef : g = b-a-1 := rfl
  have hpos : 0 < g := hg
  have hi := i.isLt
  have ha : a = core i := by simp [a,nextCore,hi]
  have hspan : b ≤ a+L := by
    rw [ha]
    by_cases hn : i.val+1 < k
    · have he : b = core ⟨i.val+1,hn⟩ := by simp [b,nextCore,hn]
      have hlt := hc ⟨i.val+1,hn⟩
      omega
    · have he : b = core ⟨0,hk⟩+L := by simp [b,nextCore,hn]
      have hle := hm.monotone (show (⟨0,hk⟩ : Fin k) ≤ i by
        change 0 ≤ i.val
        omega)
      omega
  have hcap : b < 2*L := by
    have hlt := hc i
    omega
  change Nonempty (Polar.WallChain (p.radius a) (p.radius b)
    (p.theta b-p.theta a) (g-1))
  apply GeneralChains.chain p a b w (g-1)
  · dsimp [w]
    omega
  · dsimp [w]
    omega
  · intro j hj
    dsimp [w]
    omega
  · intro j hj
    have h : j < g := by omega
    exact gap_wall_at hk p core hc hm hw i j h
  · exact hspan
  · exact hcap


/-- The abstract physical wall count agrees exactly with the original
weak-composition coordinate, not just with an upper or lower estimate. -/
theorem gap_count_exact {k L : ℕ} (hk : 0 < k)
    (p : GeneralChains.Order L) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core)
    (hw : ∀ a : ℕ, a < L → (∀ j, core j ≠ a) → p.radius a = B)
    (i : Fin k) :
    (GeneralChains.arcWalls p (nextCore hk L core i.val)
      (nextCore hk L core (i.val+1))).card = gaps hk L core i := by
  unfold gaps
  apply GeneralChains.arcWalls_card_gap
  intro a ha hb
  exact gap_positions_wall hk p core hc hm hw i a ha hb


/-- Select all core and wall indices from a physical ordered packing.
The sorted embeddings are determined by the actual layer partition,
not by a guessed numerical class. -/
theorem select_layers {L : ℕ} (p : GeneralChains.Order L) :
    ∃ s : Finset (Fin L),
      (∀ i : Fin L, i ∈ s ↔ p.radius i.val = B) ∧
      ∃ wall : Fin s.card → ℕ,
        (∀ i, wall i < L) ∧ StrictMono wall ∧
        (∀ i, p.radius (wall i) = B) ∧
      ∃ core : Fin (sᶜ : Finset (Fin L)).card → ℕ,
        (∀ i, core i < L) ∧ StrictMono core ∧
        (∀ i, p.radius (core i) ≠ B) ∧
        (∀ a : ℕ, a < L → (∀ j, core j ≠ a) → p.radius a = B) := by
  classical
  let s := (Finset.univ : Finset (Fin L)).filter (fun i => p.radius i.val = B)
  have hs (i : Fin L) : i ∈ s ↔ p.radius i.val = B := by simp [s]
  let ew := s.orderEmbOfFin (rfl : s.card = s.card)
  let ec := (sᶜ : Finset (Fin L)).orderEmbOfFin
    (rfl : (sᶜ : Finset (Fin L)).card = (sᶜ : Finset (Fin L)).card)
  refine ⟨s,hs,fun i => (ew i).val,?_,?_,?_,fun i => (ec i).val,?_,?_,?_,?_⟩
  · intro i
    exact (ew i).isLt
  · intro i j hij
    exact ew.strictMono hij
  · intro i
    exact (hs _).mp (Finset.orderEmbOfFin_mem s rfl i)
  · intro i
    exact (ec i).isLt
  · intro i j hij
    exact ec.strictMono hij
  · intro i h
    have hm := Finset.orderEmbOfFin_mem (sᶜ : Finset (Fin L)) rfl i
    exact (Finset.mem_compl.mp hm) ((hs _).mpr h)
  · intro a ha hnot
    by_contra hn
    have hm : (⟨a,ha⟩ : Fin L) ∈ (sᶜ : Finset (Fin L)) :=
      Finset.mem_compl.mpr (fun h => hn ((hs _).mp h))
    have he : ∃ j, ec j = (⟨a,ha⟩ : Fin L) := by
      have hr : Set.range ec = (↑(sᶜ : Finset (Fin L)) : Set (Fin L)) :=
        Finset.range_orderEmbOfFin _ _
      change (⟨a,ha⟩ : Fin L) ∈ Set.range ec
      rw [hr]
      exact hm
    obtain ⟨j,hj⟩ := he
    exact hnot j (congrArg Fin.val hj)


/-- Every wall occurs exactly once in a full turn starting at a
non-wall center. The explicit index map also handles the cyclic cut. -/
theorem full_arc_count {L : ℕ} (p : GeneralChains.Order L)
    (s : Finset (Fin L)) (hs : ∀ i : Fin L, i ∈ s ↔ p.radius i.val = B)
    (a : ℕ) (ha : a < L) (hn : p.radius a ≠ B) :
    (GeneralChains.arcWalls p a (a+L)).card = s.card := by
  classical
  let e : Fin L ↪ ℕ := ⟨fun i => if i.val ≤ a then i.val+L else i.val, by
    intro i j h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    change (if i.val ≤ a then i.val+L else i.val) =
      (if j.val ≤ a then j.val+L else j.val) at h
    split at h <;> split at h <;> omega⟩
  have he : GeneralChains.arcWalls p a (a+L) = s.map e := by
    ext z
    simp only [GeneralChains.mem_arcWalls,Finset.mem_map]
    constructor
    · rintro ⟨haz,hza,hr⟩
      by_cases hz : z < L
      · let i : Fin L := ⟨z,hz⟩
        refine ⟨i,(hs i).mpr hr,?_⟩
        change (if z ≤ a then z+L else z) = z
        simp [not_le.mpr haz]
      · have hz' : z-L < L := by omega
        let i : Fin L := ⟨z-L,hz'⟩
        have hper := p.radius_period (z-L) hz'
        rw [show z-L+L = z by omega] at hper
        refine ⟨i,(hs i).mpr (hper.symm.trans hr),?_⟩
        change (if z-L ≤ a then z-L+L else z-L) = z
        rw [if_pos (by omega)]
        omega
    · rintro ⟨i,hi,rfl⟩
      have hir := (hs i).mp hi
      have hil := i.isLt
      change a < (if i.val ≤ a then i.val+L else i.val) ∧
        (if i.val ≤ a then i.val+L else i.val) < a+L ∧
        p.radius (if i.val ≤ a then i.val+L else i.val) = B
      by_cases h : i.val ≤ a
      · have hne : i.val ≠ a := by
          intro heq
          rw [heq] at hir
          exact hn hir
        simp only [if_pos h]
        exact ⟨by omega,by omega,(p.radius_period _ hil).trans hir⟩
      · simp only [if_neg h]
        exact ⟨by omega,by omega,hir⟩
  rw [he,Finset.card_map]


/-- The count along a sequence of consecutive arcs is the sum of its
gap counts, provided every intervening endpoint is a non-wall center.
This induction is independent of the length of the composition. -/
theorem arc_count_range {L : ℕ} (p : GeneralChains.Order L)
    (f : ℕ → ℕ) (a d : ℕ)
    (hm : ∀ j, j < d → f (a+j) ≤ f (a+j+1))
    (hn : ∀ j, j < d → p.radius (f (a+j)) ≠ B) :
    (GeneralChains.arcWalls p (f a) (f (a+d))).card =
      ((List.range d).map (fun j =>
        (GeneralChains.arcWalls p (f (a+j)) (f (a+j+1))).card)).sum := by
  induction d with
  | zero =>
    have he : GeneralChains.arcWalls p (f a) (f a) = ∅ := by
      ext z
      simp only [GeneralChains.mem_arcWalls,Finset.notMem_empty]
      exact ⟨fun h => (not_lt_of_ge h.1.le) h.2.1,False.elim⟩
    simp [he]
  | succ d ih =>
    have hm' : ∀ j, j < d → f (a+j) ≤ f (a+j+1) :=
      fun j hj => hm j (by omega)
    have hn' : ∀ j, j < d → p.radius (f (a+j)) ≠ B :=
      fun j hj => hn j (by omega)
    have hmono : ∀ j, j ≤ d → f a ≤ f (a+j) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ihj =>
        exact (ihj (by omega)).trans (by
          simpa [Nat.add_assoc] using hm' j (by omega))
    have hle := hmono d le_rfl
    rw [show a+(d+1) = a+d+1 by omega,
      GeneralChains.arcWalls_card_split p (f a) (f (a+d)) (f (a+d+1))
        hle (hm d (by omega)) (hn d (by omega)),
      ih hm' hn',List.range_succ,List.map_append,List.sum_append]
    simp

/-- Extend the core index periodically to the second revolution. -/
def cyclicCore {k : ℕ} (L : ℕ) (core : Fin k → ℕ) (i : ℕ) : ℕ :=
  if h : i < k then core ⟨i,h⟩
  else if h : i < 2*k then core ⟨i-k,by omega⟩+L
  else 0

theorem cyclicCore_first {k : ℕ} (L : ℕ) (core : Fin k → ℕ)
    (i : ℕ) (hi : i < k) :
    cyclicCore L core i = core ⟨i,hi⟩ := by simp [cyclicCore,hi]

theorem cyclicCore_second {k : ℕ} (L : ℕ) (core : Fin k → ℕ)
    (i : ℕ) (hi : i < k) :
    cyclicCore L core (i+k) = core ⟨i,hi⟩+L := by
  have h1 : ¬ i+k < k := by omega
  have h2 : i+k < 2*k := by omega
  simp [cyclicCore,h1,h2]

/-- The second-turn arcs have the same wall counts as the corresponding
first-turn arcs. This is an exact bijection by translation of indices. -/
theorem arc_count_period {L : ℕ} (p : GeneralChains.Order L)
    (a b : ℕ) (hb : b ≤ L) :
    (GeneralChains.arcWalls p (a+L) (b+L)).card =
      (GeneralChains.arcWalls p a b).card := by
  classical
  let e : ℕ ↪ ℕ := ⟨fun z => z+L,by intro i j h; dsimp at h; omega⟩
  have he : GeneralChains.arcWalls p (a+L) (b+L) =
      (GeneralChains.arcWalls p a b).map e := by
    ext z
    simp only [GeneralChains.mem_arcWalls,Finset.mem_map]
    constructor
    · rintro ⟨ha,hz,hr⟩
      have hl : z-L < L := by omega
      have hp := p.radius_period (z-L) hl
      rw [show z-L+L = z by omega] at hp
      refine ⟨z-L,⟨by omega,by omega,hp.symm.trans hr⟩,?_⟩
      change z-L+L = z
      omega
    · rintro ⟨u,⟨ha,hu,hr⟩,rfl⟩
      change a+L < u+L ∧ u+L < b+L ∧ p.radius (u+L) = B
      exact ⟨by omega,by omega,(p.radius_period u (by omega)).trans hr⟩
  rw [he,Finset.card_map]


/-- Core positions in the two-turn extension are strictly ordered,
including the join between the revolutions. -/
theorem cyclicCore_step {k L : ℕ} (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core)
    (i : ℕ) (hi : i+1 < 2*k) :
    cyclicCore L core i < cyclicCore L core (i+1) := by
  by_cases h : i+1 < k
  · rw [cyclicCore_first L core i (by omega),cyclicCore_first L core (i+1) h]
    exact hm (by change i < i+1; omega)
  · by_cases h' : i < k
    · have he : i+1 = k := by omega
      have hsecond : cyclicCore L core k = core ⟨0,by omega⟩+L := by
        simpa only [Nat.zero_add] using cyclicCore_second L core 0 (by omega)
      rw [cyclicCore_first L core i h',he,hsecond]
      have ht := hc ⟨i,h'⟩
      omega
    · have ha : i-k < k := by omega
      have hb : i+1-k < k := by omega
      have h1 : cyclicCore L core i = core ⟨i-k,ha⟩+L := by
        simpa [show i-k+k = i by omega] using cyclicCore_second L core (i-k) ha
      have h2 : cyclicCore L core (i+1) = core ⟨i+1-k,hb⟩+L := by
        simpa [show i+1-k+k = i+1 by omega] using cyclicCore_second L core (i+1-k) hb
      rw [h1,h2]
      have ht := hm (show (⟨i-k,ha⟩ : Fin k) < ⟨i+1-k,hb⟩ by
        change i-k < i+1-k
        omega)
      omega

theorem cyclicCore_nonwall {k L : ℕ} (p : GeneralChains.Order L)
    (core : Fin k → ℕ) (hc : ∀ i, core i < L)
    (hn : ∀ i, p.radius (core i) ≠ B)
    (i : ℕ) (hi : i < 2*k) :
    p.radius (cyclicCore L core i) ≠ B := by
  by_cases h : i < k
  · rw [cyclicCore_first L core i h]
    exact hn _
  · have ha : i-k < k := by omega
    have he : cyclicCore L core i = core ⟨i-k,ha⟩+L := by
      simpa [show i-k+k = i by omega] using cyclicCore_second L core (i-k) ha
    rw [he,p.radius_period _ (hc _)]
    exact hn _

/-- Arbitrary arcs in the two-turn core sequence decompose into
exactly the physical wall counts of consecutive gaps. -/
theorem cyclic_arc_count {k L : ℕ} (p : GeneralChains.Order L)
    (core : Fin k → ℕ) (hc : ∀ i, core i < L)
    (hm : StrictMono core) (hn : ∀ i, p.radius (core i) ≠ B)
    (a d : ℕ) (h : a+d < 2*k) :
    (GeneralChains.arcWalls p (cyclicCore L core a)
      (cyclicCore L core (a+d))).card =
      ((List.range d).map (fun j =>
        (GeneralChains.arcWalls p (cyclicCore L core (a+j))
          (cyclicCore L core (a+j+1))).card)).sum := by
  apply arc_count_range
  · intro j hj
    exact (cyclicCore_step core hc hm (a+j) (by omega)).le
  · intro j hj
    exact cyclicCore_nonwall p core hc hn (a+j) (by omega)


/-- On the first revolution the cyclic extension agrees with nextCore,
including its final endpoint. -/
theorem cyclicCore_eq_next {k L : ℕ} (hk : 0 < k)
    (core : Fin k → ℕ) (i : ℕ) (hi : i ≤ k) :
    cyclicCore L core i = nextCore hk L core i := by
  by_cases h : i < k
  · simp [cyclicCore,nextCore,h]
  · have he : i = k := by omega
    subst i
    simp [cyclicCore,nextCore,show k < 2*k by omega]

/-- All gaps in the two-turn extension have the count of their
corresponding first-turn gap. -/
theorem cyclic_gap_count {k L : ℕ} (hk : 0 < k)
    (p : GeneralChains.Order L) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core)
    (hw : ∀ a : ℕ, a < L → (∀ j, core j ≠ a) → p.radius a = B)
    (a : ℕ) (ha : a+1 < 2*k) :
    (GeneralChains.arcWalls p (cyclicCore L core a)
      (cyclicCore L core (a+1))).card =
      gaps hk L core ⟨a%k,Nat.mod_lt _ hk⟩ := by
  by_cases h : a < k
  · rw [cyclicCore_eq_next hk core a h.le,
      cyclicCore_eq_next hk core (a+1) (by omega)]
    have he : (⟨a%k,Nat.mod_lt _ hk⟩ : Fin k) = ⟨a,h⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt h
    rw [he]
    exact gap_count_exact hk p core hc hm hw ⟨a,h⟩
  · have h₁ : a-k < k := by omega
    have h₂ : a+1-k < k := by omega
    have h₃ : a-k+1 = a+1-k := by omega
    have he₁ : cyclicCore L core a = core ⟨a-k,h₁⟩+L := by
      simpa [show a-k+k = a by omega] using cyclicCore_second L core (a-k) h₁
    have he₂ : cyclicCore L core (a+1) = core ⟨a+1-k,h₂⟩+L := by
      simpa [show a+1-k+k = a+1 by omega] using cyclicCore_second L core (a+1-k) h₂
    rw [he₁,he₂,arc_count_period p _ _ (hc _).le]
    have he : (⟨a%k,Nat.mod_lt _ hk⟩ : Fin k) = ⟨a-k,h₁⟩ := by
      apply Fin.ext
      change a%k = a-k
      calc
        a%k = ((a-k)+k)%k := by rw [show a-k+k = a by omega]
        _ = a-k := by simp [Nat.add_mod,Nat.mod_eq_of_lt h₁]
    rw [he]
    have hg := gap_count_exact hk p core hc hm hw ⟨a-k,h₁⟩
    simpa only [nextCore,dif_pos h₁,show (a-k)+1 < k by omega,
      show a-k+1 = a+1-k by omega,dif_pos h₂] using hg

/-- Exact equality with the archived cyclicCount formula, for every
directed arc. The supplied gap list is derived from the physical
packing; no solver result is used. -/
theorem cyclicCount_eq_arc {k L : ℕ} (hk : 0 < k)
    (p : GeneralChains.Order L) (core : Fin k → ℕ)
    (hc : ∀ i, core i < L) (hm : StrictMono core)
    (hn : ∀ i, p.radius (core i) ≠ B)
    (hw : ∀ a : ℕ, a < L → (∀ j, core j ≠ a) → p.radius a = B)
    (i j : Fin k) :
    (GeneralChains.arcWalls p (core i)
      (core j+(if j < i then L else 0))).card =
      ReplayRules.cyclicCount (List.ofFn (gaps hk L core)) i.val j.val := by
  let d := (j.val+k-i.val)%k
  have hd : d < k := Nat.mod_lt _ hk
  have hdist : i.val+d = j.val+(if j < i then k else 0) := by
    have hi := i.isLt
    have hj := j.isLt
    change i.val+(j.val+k-i.val)%k = _
    by_cases h : j < i
    · change j.val < i.val at h
      simp only [if_pos (show j < i from h),Nat.mod_eq_of_lt (show j.val+k-i.val < k by omega)]
      omega
    · have h' : i.val ≤ j.val := le_of_not_gt h
      have he : j.val+k-i.val = (j.val-i.val)+k := by omega
      have hlt : j.val-i.val < k := by omega
      have hmod : (j.val+k-i.val)%k = j.val-i.val := by
        rw [he]
        simp [Nat.add_mod,Nat.mod_eq_of_lt hlt]
      rw [hmod,if_neg h,Nat.add_zero]
      omega
  have hend : cyclicCore L core (i.val+d) =
      core j+(if j < i then L else 0) := by
    rw [hdist]
    by_cases h : j < i
    · simp only [if_pos h]
      exact cyclicCore_second L core j.val j.isLt
    · simp only [if_neg h,Nat.add_zero]
      exact cyclicCore_first L core j.val j.isLt
  rw [← cyclicCore_first L core i.val i.isLt,← hend,
    cyclic_arc_count p core hc hm hn i.val d (by have hi := i.isLt; omega)]
  unfold ReplayRules.cyclicCount
  simp only [List.length_ofFn]
  change (List.map _ (List.range d)).sum = (List.map _ (List.range d)).sum
  congr 1
  apply List.map_congr_left
  intro a ha
  have ha' := List.mem_range.mp ha
  rw [cyclic_gap_count hk p core hc hm hw (i.val+a)
    (by have hi := i.isLt; omega)]
  simp [List.getD_eq_getElem?_getD,Nat.mod_lt _ hk]


/-- Original GLOBAL_EXACT.md, sections 1--2: the physical ordered
configuration satisfies every necessary angular constraint of its
gap word, including all directed arcs and full turns. -/
theorem physical_word_of_order {k m L : ℕ} (hk : 0 < k) (hm2 : 2 ≤ m)
    (hkm : k+m = L)
    (p : GeneralChains.Order L) (core : Fin k → ℕ) (wall : Fin m → ℕ)
    (hc : ∀ i, core i < L) (hcs : StrictMono core)
    (hwl : ∀ i, wall i < L) (hws : StrictMono wall)
    (hwall : ∀ i, p.radius (wall i) = B)
    (hr : ∀ i, 0 ≤ p.radius (core i) ∧ p.radius (core i) ≤ q)
    (hw : ∀ a : ℕ, a < L → (∀ j, core j ≠ a) → p.radius a = B)
    (hfull : ∀ i, (GeneralChains.arcWalls p (core i) (core i+L)).card = m) :
    NecessaryGeometry.PhysicalWordFeasible (List.ofFn (gaps hk L core))
      (fun i => p.radius (core i)) := by
  let c := List.ofFn (gaps hk L core)
  let r : Fin k → ℝ := fun i => p.radius (core i)
  let t : Fin k → ℝ := fun i => p.theta (core i)
  have hcn (i : Fin k) : p.radius (core i) ≠ B := by
    have hq : q < B := by norm_num [Table.q,Table.B]
    exact ne_of_lt ((hr i).2.trans_lt hq)
  have hsum : c.sum = m := by
    dsimp [c]
    rw [ofFn_sum]
    have hh := gap_sum hk L core hc hcs
    omega
  change NecessaryGeometry.WordFeasible 1 c (NecessaryGeometry.gridPoint 1 r)
  unfold NecessaryGeometry.WordFeasible
  rw [hsum]
  refine ⟨t,?_,?_,?_,?_,?_,?_,GeneralChains.outer_gaps p wall hm2 hwl hws hwall⟩
  · intro i
    exact (NecessaryGeometry.gridPoint_nonneg_iff 1 (by decide) r i).2 (hr i).1
  · intro i
    rw [NecessaryGeometry.gridPoint_radius 1 (by decide : 0 < 1)]
    have hq : 0 ≤ q := by norm_num [Table.q]
    have hb : q^2 ≤ B^2-4 := by norm_num [Table.q,Table.B]
    have hi := hr i
    have hh := mul_nonneg (sub_nonneg.mpr hi.2) (add_nonneg hq hi.1)
    dsimp [r]
    nlinarith
  · intro i j hij
    let e := core j+(if j < i then L else 0)
    have hb : core i < e ∧ e < core i+L ∧ e < 2*L := by
      have hi := hc i
      have hj := hc j
      by_cases h : j < i
      · have hh := hcs h
        simp [e,h]
        omega
      · have hh := hcs (lt_of_le_of_ne (le_of_not_gt h) hij)
        simp [e,h]
        omega
    have he : p.theta e-p.theta (core i) = PruningGeometry.rarc t i j := by
      by_cases h : j < i
      · simp only [e,h,if_true,PruningGeometry.rarc,t]
        rw [p.theta_period _ (hc j)]
        ring
      · simp [e,h,PruningGeometry.rarc,t]
    rw [← he]
    have h₁ := p.mono hb.1.le
    have h₂ := p.mono hb.2.1.le
    rw [p.theta_period _ (hc i)] at h₂
    constructor <;> linarith
  · intro i j hij
    let e := core j+(if j < i then L else 0)
    have hb : core i < e ∧ e < core i+L ∧ e < 2*L := by
      have hi := hc i
      have hj := hc j
      by_cases h : j < i
      · have hh := hcs h
        simp [e,h]
        omega
      · have hh := hcs (lt_of_le_of_ne (le_of_not_gt h) hij)
        simp [e,h]
        omega
    have he : p.theta e-p.theta (core i) = PruningGeometry.rarc t i j := by
      by_cases h : j < i
      · simp only [e,h,if_true,PruningGeometry.rarc,t]
        rw [p.theta_period _ (hc j)]
        ring
      · simp [e,h,PruningGeometry.rarc,t]
    have hrad : p.radius e = r j := by
      by_cases h : j < i
      · simp only [e,h,if_true,r]
        exact p.radius_period _ (hc j)
      · simp [e,h,r]
    rw [NecessaryGeometry.gridPoint_radius 1 (by decide : 0 < 1),
      NecessaryGeometry.gridPoint_radius 1 (by decide : 0 < 1),← he]
    have hh := p.sep (core i) e hb.1 hb.2.1 hb.2.2
    rw [hrad] at hh
    exact hh
  · intro i j hij hC
    let e := core j+(if j < i then L else 0)
    have hb : core i < e ∧ e < core i+L ∧ e < 2*L := by
      have hi := hc i
      have hj := hc j
      by_cases h : j < i
      · have hh := hcs h
        simp [e,h]
        omega
      · have hh := hcs (lt_of_le_of_ne (le_of_not_gt h) hij)
        simp [e,h]
        omega
    have he : p.theta e-p.theta (core i) = PruningGeometry.rarc t i j := by
      by_cases h : j < i
      · simp only [e,h,if_true,PruningGeometry.rarc,t]
        rw [p.theta_period _ (hc j)]
        ring
      · simp [e,h,PruningGeometry.rarc,t]
    have hrad : p.radius e = r j := by
      by_cases h : j < i
      · simp only [e,h,if_true,r]
        exact p.radius_period _ (hc j)
      · simp [e,h,r]
    have hcount : (GeneralChains.arcWalls p (core i) e).card =
        ReplayRules.cyclicCount c i.val j.val :=
      cyclicCount_eq_arc hk p core hc hcs hcn hw i j
    have hh := GeneralChains.arc_chain p (core i) e
      (by rw [hcount]; omega) hb.2.1.le hb.2.2
    rw [hcount,hrad,he] at hh
    simpa only [NecessaryGeometry.gridPoint_radius 1 (by decide : 0 < 1),r] using hh
  · intro i
    have hh := GeneralChains.arc_chain p (core i) (core i+L)
      (by rw [hfull i]; omega) le_rfl (by have hi := hc i; omega)
    rw [hfull i,p.radius_period _ (hc i),p.theta_period _ (hc i)] at hh
    rw [show p.theta (core i)+2*Real.pi-p.theta (core i) = 2*Real.pi by ring] at hh
    simpa only [NecessaryGeometry.gridPoint_radius 1 (by decide : 0 < 1),r] using hh

#print axioms physical_word_of_order

#print axioms cyclic_gap_count
#print axioms cyclicCount_eq_arc

#print axioms cyclic_arc_count

#print axioms arc_count_range
#print axioms cyclicCore_second
#print axioms arc_count_period

#print axioms full_arc_count

#print axioms select_layers

#print axioms gap_count_exact

#print axioms gap_chain

#print axioms gap_positions_wall
#print axioms gap_wall_at

#print axioms wall_card
#print axioms core_card
#print axioms profiles
#print axioms gap_sum
#print axioms gap_word

end CirclePacking21.LayerCounts
