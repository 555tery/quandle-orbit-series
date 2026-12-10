import CirclePacking21PruningGeometry
import CirclePacking21OrderedChains

/-! General wall-chain construction. The index map can be computed from
any weak gap composition. The geometric proof is independent of the
word, grid, and number of core centers. -/
namespace CirclePacking21.GeneralChains

open CirclePacking21.Geometry CirclePacking21.PruningGeometry CirclePacking21.ReplayRules
open scoped BigOperators
set_option maxHeartbeats 0

local notation "B" => (CirclePacking21.Table.B : ℝ)

/-- A two-revolution ordered sequence of radii and angles.
Separation is required only between distinct physical centers. -/
structure Order (L : ℕ) where
  theta : ℕ → ℝ
  radius : ℕ → ℝ
  mono : Monotone theta
  theta_period : ∀ a, a < L → theta (a+L) = theta a+2*Real.pi
  radius_period : ∀ a, a < L → radius (a+L) = radius a
  sep : ∀ a b, a < b → b < a+L → b < 2*L →
    4 ≤ sqDist (radius a) (radius b) (Real.cos (theta b-theta a))

/-- All wall indices of an arc, in order. The endpoints may denote
the same core in different revolutions. -/
theorem chain {L : ℕ} (p : Order L) (a b : ℕ)
    (w : ℕ → ℕ) (k : ℕ)
    (ha : a < w 0) (hb : w k < b)
    (hmono : ∀ j, j < k → w j < w (j+1))
    (hwall : ∀ j, j ≤ k → p.radius (w j) = B)
    (hspan : b ≤ a+L) (hcap : b < 2*L) :
    Nonempty (Polar.WallChain (p.radius a) (p.radius b)
      (p.theta b-p.theta a) k) := by
  have hwm (i j : ℕ) (hij : i ≤ j) (hj : j ≤ k) : w i ≤ w j := by
    induction j generalizing i with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      exact le_rfl
    | succ j ih =>
      by_cases he : i = j+1
      · subst i
        exact le_rfl
      · exact (ih i (by omega) (by omega)).trans (hmono j (by omega)).le
  have hfirst : w 0 ≤ w k := hwm 0 k (by omega) (by omega)
  let f := p.theta (w 0)-p.theta a
  let g := p.theta b-p.theta (w k)
  let mid (j : Fin k) := p.theta (w (j.val+1))-p.theta (w j.val)
  refine ⟨⟨f,g,mid,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact sub_nonneg.mpr (p.mono ha.le)
  · exact sub_nonneg.mpr (p.mono hb.le)
  · intro j
    exact sub_nonneg.mpr (p.mono (hmono j.val j.isLt).le)
  · have h := p.sep a (w 0) ha (by omega) (by omega)
    rw [hwall 0 (by omega)] at h
    exact h
  · have h := p.sep (w k) b hb (by omega) hcap
    rw [hwall k (by omega),sqDist_symm] at h
    exact h
  · intro j
    have hj := j.isLt
    have h0 := hwm 0 j.val (by omega) (by omega)
    have h1 := hwm (j.val+1) k (by omega) (by omega)
    have h := p.sep (w j.val) (w (j.val+1)) (hmono j.val hj)
      (by omega) (by omega)
    rw [hwall _ (by omega),hwall _ (by omega)] at h
    exact h
  · have h := OrderedChains.sum_diffs (fun j => p.theta (w j)) k
    change (∑ j : Fin k, mid j) = _ at h
    rw [h]
    dsimp [f,g]
    linarith

/-- Finite combinatorial data for a cyclic word, to be checked by
integer arithmetic. No real-angle inequalities are included here. -/
structure Layout (n m L : ℕ) (C : Fin n → Fin n → ℕ) where
  core : Fin n → ℕ
  core_lt : ∀ i, core i < L
  core_strict : StrictMono core
  walls : Fin m → ℕ
  wall_lt : ∀ j, walls j < L
  wall_strict : StrictMono walls
  arcWall : Fin n → Fin n → ℕ → ℕ
  fullWall : Fin n → ℕ → ℕ
  arc_bounds : ∀ i j, i ≠ j → C i j ≠ 0 →
    core i < arcWall i j 0 ∧
    arcWall i j (C i j-1) < core j+(if j < i then L else 0) ∧
    (∀ k, k < C i j-1 → arcWall i j k < arcWall i j (k+1))
  full_bounds : ∀ i,
    core i < fullWall i 0 ∧ fullWall i (m-1) < core i+L ∧
    (∀ k, k < m-1 → fullWall i k < fullWall i (k+1))

/-- Outer gaps in a full revolution, using the last-to-first edge. -/
theorem outer_gaps {L m : ℕ} (p : Order L) (w : Fin m → ℕ)
    (hm : 2 ≤ m) (hw : ∀ j, w j < L)
    (hs : StrictMono w) (hr : ∀ j, p.radius (w j) = B) :
    ∃ g : Fin m → ℝ,
      (∀ i, 0 ≤ g i ∧ 4 ≤ sqDist B B (Real.cos (g i))) ∧
      (∑ i, g i) ≤ 2*Real.pi := by
  let f : ℕ → ℝ := fun j =>
    if h : j < m then p.theta (w ⟨j,h⟩)
    else p.theta (w ⟨0,by omega⟩)+2*Real.pi
  let g : Fin m → ℝ := fun j => f (j.val+1)-f j.val
  refine ⟨g,?_,?_⟩
  · intro i
    have hi := i.isLt
    by_cases h : i.val+1 < m
    · let j : Fin m := ⟨i.val+1,h⟩
      have hlt : w i < w j := hs (by change i.val < i.val+1; omega)
      have hsep := p.sep (w i) (w j) hlt (by have hh := hw j; omega)
        (by have hh := hw j; omega)
      rw [hr,hr] at hsep
      have he : g i = p.theta (w j)-p.theta (w i) := by
        simp [g,f,h,hi,j]
      rw [he]
      exact ⟨sub_nonneg.mpr (p.mono hlt.le),hsep⟩
    · let z : Fin m := ⟨0,by omega⟩
      have hz : z < i := by change 0 < i.val; omega
      have hlt := hs hz
      have hwz := hw z
      have hwi := hw i
      have hsep := p.sep (w i) (w z+L) (by omega) (by omega) (by omega)
      rw [hr,p.radius_period _ hwz,hr,p.theta_period _ hwz] at hsep
      have he : g i = p.theta (w z)+2*Real.pi-p.theta (w i) := by
        simp [g,f,h,hi,z]
      rw [he]
      refine ⟨?_,hsep⟩
      have hangle := p.mono (show w i ≤ w z+L by omega)
      rw [p.theta_period _ hwz] at hangle
      exact sub_nonneg.mpr hangle
  · have h := OrderedChains.sum_diffs f m
    change (∑ i, g i) = f m-f 0 at h
    rw [h]
    simp [f,show 0 < m by omega]

/-- The geometric reduction for every composition, with the actual
index data and wall radii supplied. In particular both the full-turn
wall bound and the zero-wall arcs are covered. -/
theorem angular {n m L N : ℕ} {C : Fin n → Fin n → ℕ}
    (p : Order L) (d : Layout n m L C) (hm : 2 ≤ m)
    (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (hc : ∀ i, (CoarseTable.rad N (x i))^2 ≤ B^2-4)
    (hr : ∀ i, p.radius (d.core i) = CoarseTable.rad N (x i))
    (hw : ∀ j, p.radius (d.walls j) = B)
    (ha : ∀ i j, i ≠ j → C i j ≠ 0 → ∀ k, k ≤ C i j-1 →
      p.radius (d.arcWall i j k) = B)
    (hf : ∀ i k, k ≤ m-1 → p.radius (d.fullWall i k) = B) :
    Angular N m C x (fun i => p.theta (d.core i)) := by
  let t : Fin n → ℝ := fun i => p.theta (d.core i)
  let endAt (i j : Fin n) := d.core j+(if j < i then L else 0)
  have hidx (i j : Fin n) (hne : i ≠ j) :
      d.core i < endAt i j ∧ endAt i j < d.core i+L ∧ endAt i j < 2*L := by
    have hi := d.core_lt i
    have hj := d.core_lt j
    by_cases h : j < i
    · have hlt := d.core_strict h
      simp [endAt,h]
      omega
    · have hlt : i < j := lt_of_le_of_ne (le_of_not_gt h) hne
      have hh := d.core_strict hlt
      simp [endAt,h]
      omega
  have ht (i j : Fin n) :
      p.theta (endAt i j)-p.theta (d.core i) = rarc t i j := by
    by_cases h : j < i
    · simp only [endAt,h,if_true,rarc,t]
      rw [p.theta_period _ (d.core_lt j)]
      ring
    · simp [endAt,h,rarc,t]
  have hr' (i j : Fin n) : p.radius (endAt i j) = CoarseTable.rad N (x j) := by
    by_cases h : j < i
    · simp only [endAt,h,if_true]
      rw [p.radius_period _ (d.core_lt j),hr]
    · simp [endAt,h,hr]
  refine ⟨hx,hc,?_,?_,?_,?_,outer_gaps p d.walls hm d.wall_lt d.wall_strict hw⟩
  · intro i j hne
    obtain ⟨h1,h2,_⟩ := hidx i j hne
    rw [← ht]
    have hl := p.mono h1.le
    have hu := p.mono h2.le
    rw [p.theta_period _ (d.core_lt i)] at hu
    constructor <;> linarith
  · intro i j hne
    obtain ⟨h1,h2,h3⟩ := hidx i j hne
    have h := p.sep (d.core i) (endAt i j) h1 h2 h3
    rwa [hr,hr',ht] at h
  · intro i j hne hC
    obtain ⟨h1,h2,h3⟩ := d.arc_bounds i j hne hC
    obtain ⟨_,hspan,hcap⟩ := hidx i j hne
    have h := chain p (d.core i) (endAt i j) (d.arcWall i j) (C i j-1)
      h1 (by simpa [endAt] using h2) h3 (ha i j hne hC) hspan.le hcap
    rwa [hr,hr',ht] at h
  · intro i
    obtain ⟨h1,h2,h3⟩ := d.full_bounds i
    have h := chain p (d.core i) (d.core i+L) (d.fullWall i) (m-1)
      h1 h2 h3 (hf i) le_rfl (by have hi := d.core_lt i; omega)
    rw [p.radius_period _ (d.core_lt i),hr,p.theta_period _ (d.core_lt i)] at h
    convert h using 1 <;> ring


/-- A finite nonempty set of actual wall positions in any ordered arc
gives the corresponding chain, regardless of how many core centers
lie between them. The cardinality determines the number of middle
wall-to-wall constraints. -/
theorem finite_chain {L : ℕ} (p : Order L) (a b : ℕ)
    (s : Finset ℕ) (hn : 0 < s.card)
    (hbetween : ∀ z ∈ s, a < z ∧ z < b)
    (hwall : ∀ z ∈ s, p.radius z = B)
    (hspan : b ≤ a+L) (hcap : b < 2*L) :
    Nonempty (Polar.WallChain (p.radius a) (p.radius b)
      (p.theta b-p.theta a) (s.card-1)) := by
  classical
  let e := s.orderEmbOfFin (rfl : s.card = s.card)
  let w : ℕ → ℕ := fun j =>
    if hj : j < s.card then e ⟨j,hj⟩ else 0
  have hmem (j : ℕ) (hj : j < s.card) : w j ∈ s := by
    simp only [w,dif_pos hj]
    exact Finset.orderEmbOfFin_mem s rfl _
  apply chain p a b w (s.card-1)
  · exact (hbetween _ (hmem 0 hn)).1
  · exact (hbetween _ (hmem (s.card-1) (by omega))).2
  · intro j hj
    have h₁ : j < s.card := by omega
    have h₂ : j+1 < s.card := by omega
    simp only [w,dif_pos h₁,dif_pos h₂]
    apply e.strictMono
    change j < j+1
    omega
  · intro j hj
    exact hwall _ (hmem j (by omega))
  · exact hspan
  · exact hcap

/-- Select precisely the wall centers strictly inside an unrolled arc.
The selection is abstract geometry, not a numerical pruning rule. -/
noncomputable def arcWalls {L : ℕ} (p : Order L) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range b).filter (fun z => a < z ∧ p.radius z = B)

theorem mem_arcWalls {L : ℕ} (p : Order L) (a b z : ℕ) :
    z ∈ arcWalls p a b ↔ a < z ∧ z < b ∧ p.radius z = B := by
  classical
  simp only [arcWalls,Finset.mem_filter,Finset.mem_range]
  tauto

/-- The exact number of physical wall centers on any nonempty arc
produces the geometric inequality, including a whole revolution when
the endpoints represent the same core center. -/
theorem arc_chain {L : ℕ} (p : Order L) (a b : ℕ)
    (hn : 0 < (arcWalls p a b).card)
    (hspan : b ≤ a+L) (hcap : b < 2*L) :
    Nonempty (Polar.WallChain (p.radius a) (p.radius b)
      (p.theta b-p.theta a) ((arcWalls p a b).card-1)) := by
  apply finite_chain p a b (arcWalls p a b) hn
  · intro z hz
    obtain ⟨h₁,h₂,_⟩ := (mem_arcWalls p a b z).mp hz
    exact ⟨h₁,h₂⟩
  · intro z hz
    exact ((mem_arcWalls p a b z).mp hz).2.2
  · exact hspan
  · exact hcap


/-- An arc can be split at an interior core center without losing or
duplicating any wall position. This is the additive gap-count law. -/
theorem arcWalls_split {L : ℕ} (p : Order L) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (hb : p.radius b ≠ B) :
    arcWalls p a c = arcWalls p a b ∪ arcWalls p b c := by
  classical
  ext z
  simp only [Finset.mem_union,mem_arcWalls]
  constructor
  · rintro ⟨haz,hzc,hr⟩
    have hne : z ≠ b := by
      intro he
      subst z
      exact hb hr
    by_cases hz : z < b
    · exact Or.inl ⟨haz,hz,hr⟩
    · exact Or.inr ⟨by omega,hzc,hr⟩
  · rintro (⟨haz,hzb,hr⟩ | ⟨hbz,hzc,hr⟩)
    · exact ⟨haz,by omega,hr⟩
    · exact ⟨by omega,hzc,hr⟩

theorem arcWalls_disjoint {L : ℕ} (p : Order L) (a b c : ℕ) :
    Disjoint (arcWalls p a b) (arcWalls p b c) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  have h₁ := ((mem_arcWalls p a b z).mp hz).2.1
  have h₂ := ((mem_arcWalls p b c z).mp hz').1
  omega

theorem arcWalls_card_split {L : ℕ} (p : Order L) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) (hb : p.radius b ≠ B) :
    (arcWalls p a c).card =
      (arcWalls p a b).card+(arcWalls p b c).card := by
  classical
  rw [arcWalls_split p a b c hab hbc hb]
  exact Finset.card_union_of_disjoint (arcWalls_disjoint p a b c)

/-- If every intermediate position is a wall, the count is exactly
the integer gap length minus one. No real-valued comparison is used
by the enumeration of positions. -/
theorem arcWalls_card_gap {L : ℕ} (p : Order L) (a b : ℕ)
    (hw : ∀ z : ℕ, a < z → z < b → p.radius z = B) :
    (arcWalls p a b).card = b-a-1 := by
  classical
  let e : ℕ ↪ ℕ := ⟨fun j => a+j+1, by
    intro i j h
    change a+i+1 = a+j+1 at h
    omega⟩
  have he : arcWalls p a b = (Finset.range (b-a-1)).map e := by
    ext z
    simp only [mem_arcWalls,Finset.mem_map,Finset.mem_range]
    constructor
    · rintro ⟨haz,hzb,hr⟩
      refine ⟨z-a-1,by omega,?_⟩
      change a+(z-a-1)+1 = z
      omega
    · rintro ⟨j,hj,rfl⟩
      change a < a+j+1 ∧ a+j+1 < b ∧ p.radius (a+j+1) = B
      have h₁ : a < a+j+1 := by omega
      have h₂ : a+j+1 < b := by omega
      exact ⟨h₁,h₂,hw _ h₁ h₂⟩
  rw [he,Finset.card_map,Finset.card_range]

#print axioms arcWalls_card_split
#print axioms arcWalls_card_gap

#print axioms finite_chain
#print axioms arc_chain


/-- Consume the exact finite layout checks from the original algorithm.
No geometric claim follows merely from the arithmetic check: the
actual wall-radius and core-radius hypotheses are still explicit
in the subsequent theorem angular. -/
def layout_of_checked {n : ℕ} (c : List ℕ)
    (p : CirclePacking21.ReplayRules.Params n)
    (h : CirclePacking21.ReplayRules.layoutOK c p) :
    Layout n p.m (n+p.m) p.C := by
  obtain ⟨_,_,_,_,hc,hcs,hw,hws,ha,hf⟩ := h
  exact {
    core := fun i => coreAt c i.val
    core_lt := hc
    core_strict := fun _ _ hij => hcs _ _ hij
    walls := fun i => (wallPositions c).getD i.val 0
    wall_lt := hw
    wall_strict := fun _ _ hij => hws _ _ hij
    arcWall := fun i _ k => arcWallAt c i.val k
    fullWall := fun i k => arcWallAt c i.val k
    arc_bounds := by
      intro i j hij hC
      obtain ⟨h1,h2,h3⟩ := ha i j hij hC
      exact ⟨h1,h2,fun k hk => h3 ⟨k,hk⟩⟩
    full_bounds := by
      intro i
      obtain ⟨h1,h2,h3⟩ := hf i
      exact ⟨h1,h2,fun k hk => h3 ⟨k,hk⟩⟩ }

#print axioms layout_of_checked

#print axioms chain
#print axioms outer_gaps
#print axioms angular

end CirclePacking21.GeneralChains
