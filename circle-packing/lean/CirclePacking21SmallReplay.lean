import CirclePacking21SmallBounds
import CirclePacking21Replay

/-! A radius-independent certificate interface for small packing lower
bounds. All radii are integer grid coordinates divided by d, and
all angular lower bounds use scale 10^8. The search is external;
the Lean kernel checks only exported paths and subdivisions. -/
namespace CirclePacking21.SmallReplay

open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.Global CirclePacking21.Geometry
open CirclePacking21.PruningGeometry CirclePacking21.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def Feasible {n : ℕ} (d : ℤ) (x : Fin n → ℝ) : Prop :=
  ∃ t : Fin n → ℝ, (∀ i j, i ≠ j → 0 ≤ rarc t i j) ∧
    (∀ i j, i ≠ j → 4 ≤ sqDist (x i/d) (x j/d) (Real.cos (rarc t i j)))

def edgeOK {n : ℕ} (d : ℤ) (b : Box n) (i j : Fin n) (a : ℤ) : Bool :=
  decide (i ≠ j ∧ CoarseTable.intAngleOK d (b.lo i) (b.lo j) a ∧
    CoarseTable.intAngleOK d (b.lo i) (b.hi j) a ∧
    CoarseTable.intAngleOK d (b.hi i) (b.lo j) a ∧
    CoarseTable.intAngleOK d (b.hi i) (b.hi j) a)

theorem edge_sound {n : ℕ} (d : ℤ) (b : Box n) (x t : Fin n → ℝ)
    (hx : InBox b x)
    (ha : ∀ i j, i ≠ j → 0 ≤ rarc t i j)
    (hs : ∀ i j, i ≠ j → 4 ≤ sqDist (x i/d) (x j/d) (Real.cos (rarc t i j)))
    (i j : Fin n) (a : ℤ) (h : edgeOK d b i j a = true) :
    (a:ℝ) ≤ (100000000:ℝ)*rarc t i j := by
  obtain ⟨hne,hll,hlu,hul,huu⟩ := of_decide_eq_true h
  have hd : (0:ℝ) < d := by exact_mod_cast hll.1
  have hcert (r s : ℤ) (hh : CoarseTable.intAngleOK d r s a)
      (hp : 4 ≤ sqDist ((r:ℝ)/d) ((s:ℝ)/d) (Real.cos (rarc t i j))) :
      (a:ℝ)/100000000 ≤ rarc t i j := by
    have hc := Table.validAngle_sound _ _ _ _ (CoarseTable.intAngle_sound _ _ _ _ hh)
      (ha i j hne) (by push_cast; exact hp)
    push_cast at hc
    exact hc
  have hh := interval_angle ((b.lo i:ℝ)/d) (x i/d) ((b.hi i:ℝ)/d)
    ((b.lo j:ℝ)/d) (x j/d) ((b.hi j:ℝ)/d) (rarc t i j) ((a:ℝ)/100000000)
    ((div_le_div_iff_of_pos_right hd).2 (hx i).1)
    ((div_le_div_iff_of_pos_right hd).2 (hx i).2)
    ((div_le_div_iff_of_pos_right hd).2 (hx j).1)
    ((div_le_div_iff_of_pos_right hd).2 (hx j).2)
    (hs i j hne) (hcert _ _ hll) (hcert _ _ hlu) (hcert _ _ hul) (hcert _ _ huu)
  linarith

def edgeWeight {n : ℕ} (i j : Fin n) (a : ℤ) : ℤ :=
  a - if j < i then 628318531 else 0

def pathOK {n : ℕ} (d : ℤ) (b : Box n) :
    Fin n → List (Fin n × ℤ) → Bool
  | _, [] => true
  | i, (j,a)::ps => edgeOK d b i j a && pathOK d b j ps

def pathWeight {n : ℕ} : Fin n → List (Fin n × ℤ) → ℤ
  | _, [] => 0
  | i, (j,a)::ps => edgeWeight i j a + pathWeight j ps

def pathEnd {n : ℕ} : Fin n → List (Fin n × ℤ) → Fin n
  | i, [] => i
  | _, (j,_)::ps => pathEnd j ps

theorem path_sound {n : ℕ} (d : ℤ) (b : Box n) (x t : Fin n → ℝ)
    (hx : InBox b x)
    (ha : ∀ i j, i ≠ j → 0 ≤ rarc t i j)
    (hs : ∀ i j, i ≠ j → 4 ≤ sqDist (x i/d) (x j/d) (Real.cos (rarc t i j)))
    (i : Fin n) (ps : List (Fin n × ℤ)) (h : pathOK d b i ps = true) :
    (pathWeight i ps:ℝ) ≤ 100000000*(t (pathEnd i ps)-t i) := by
  induction ps generalizing i with
  | nil => simp [pathWeight,pathEnd]
  | cons p ps ih =>
    obtain ⟨j,a⟩ := p
    have hh : edgeOK d b i j a = true ∧ pathOK d b j ps = true := by
      simpa only [pathOK,Bool.and_eq_true] using h
    have he := edge_sound d b x t hx ha hs i j a hh.1
    have hp := ih j hh.2
    have ht := PruningGeometry.tau_cert
    simp only [pathWeight,pathEnd,Int.cast_add,edgeWeight,Int.cast_sub]
    by_cases hw : j < i
    · simp [rarc,hw] at he ⊢
      linarith
    · simp [rarc,hw] at he ⊢
      linarith

inductive Rule (n : ℕ) where
  | cycle (start : Fin n) (path : List (Fin n × ℤ))
  | pair (i j : Fin n)

def reject {n : ℕ} (d : ℤ) (b : Box n) : Rule n → Bool
  | .cycle i ps => pathOK d b i ps &&
      decide (pathEnd i ps = i ∧ 0 < pathWeight i ps)
  | .pair i j => decide (0 < d ∧ i ≠ j ∧ 0 ≤ b.lo i ∧ 0 ≤ b.lo j ∧
      b.hi i + b.hi j < 2*d)

theorem reject_sound {n : ℕ} (d : ℤ) (b : Box n) (rule : Rule n)
    (h : reject d b rule = true) : ¬ HasPoint (Feasible d) b := by
  rintro ⟨x,hx,t,ha,hs⟩
  cases rule with
  | cycle i ps =>
    have hh : pathOK d b i ps = true ∧ decide (pathEnd i ps = i ∧
        0 < pathWeight i ps) = true := by simpa only [reject,Bool.and_eq_true] using h
    obtain ⟨hend,hpos⟩ := of_decide_eq_true hh.2
    have hp := path_sound d b x t hx ha hs i ps hh.1
    rw [hend,sub_self,mul_zero] at hp
    have hpos' : (0:ℝ) < pathWeight i ps := by exact_mod_cast hpos
    linarith
  | pair i j =>
    obtain ⟨hd,hne,hli,hlj,hu⟩ := of_decide_eq_true h
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hi : 0 ≤ x i/d := div_nonneg (le_trans (by exact_mod_cast hli) (hx i).1) hd'.le
    have hj : 0 ≤ x j/d := div_nonneg (le_trans (by exact_mod_cast hlj) (hx j).1) hd'.le
    have hh := Profile.pair_radius_sum _ _ _ hi hj (hs i j hne)
    have hsum : (b.hi i:ℝ)+(b.hi j:ℝ) < 2*(d:ℝ) := by exact_mod_cast hu
    rw [← add_div] at hh
    have hmul := (le_div_iff₀ hd').mp hh
    linarith [(hx i).2,(hx j).2]

/-- Check an arbitrary finite stream of the existing subdivision and
shaving events. There is no terminal-success or budget-exhaustion
case for a smaller-packing lower bound. -/
theorem stream_exclusion {n : ℕ} (d : ℤ) (es : List (Event n (Rule n)))
    (bs cs : List (Box n))
    (h : runEvents (reject d) (fun _ _ => false) (fun _ => false)
      (fun _ _ _ _ => false) es bs = some cs)
    (hp : ∃ b ∈ bs, HasPoint (Feasible d) b) :
    ∃ b ∈ cs, HasPoint (Feasible d) b := by
  rcases runEvents_sound (Feasible d) False (reject d)
    (fun _ _ => false) (fun _ => false) (fun _ _ _ _ => false)
    (reject_sound d) (by simp) (by simp) (by simp) es bs cs h hp with hf | hh
  · exact False.elim hf
  · exact hh

#print axioms edge_sound
#print axioms path_sound
#print axioms reject_sound
#print axioms stream_exclusion


/-- The box uses a common 1/1000 radius grid. Walls are exact, while
the core cap is rounded strictly outwards. -/
def root14 (walls : Finset (Fin 14)) : Box 14 :=
  ⟨fun i => if i ∈ walls then 3312 else 0,
    fun i => if i ∈ walls then 3312 else 2105⟩

theorem lower14_of_boxes
    (h : ∀ s : Finset (Fin 14), 7 ≤ s.card → s.card ≤ 10 →
      ¬ HasPoint (Feasible 1000) (root14 s)) :
    LeapsInBounds.CircleInCircle.LowerBound 14 (1+(3312:ℝ)/1000) := by
  intro R c hp
  by_contra! hR
  have hp' : IsPacking (1+(3312:ℝ)/1000) c := by
    refine ⟨by linarith,?_,hp.2.2⟩
    intro i p hmem
    have hh := hp.2.1 i hmem
    rw [Metric.mem_closedBall] at hh ⊢
    linarith
  obtain ⟨r,t,s,hmlo,hmhi,_,_,hmem,hcore,hm,ht,hsep⟩ :=
    SmallBounds.layers14 c hp'
  apply h s hmlo hmhi
  let x : Fin 14 → ℝ := fun i => 1000*r i
  have hbox : InBox (root14 s) x := by
    intro i
    by_cases hi : i ∈ s
    · have hh := (hmem i).mp hi
      norm_num [root14,hi,x,hh]
    · have hh := hcore i hi
      have hc : LayerProjection.threshold ((3312:ℝ)/1000) ≤ 2105/1000 := by
        norm_num [LayerProjection.threshold]
      simp only [root14,hi,if_false,Int.cast_zero,Int.cast_ofNat,x]
      constructor <;> linarith [hh.1,hh.2]
  refine ⟨x,hbox,t,?_,?_⟩
  · intro i j _
    by_cases hij : j < i
    · have hi := (ht i).2
      have hj := (ht j).1
      simp [rarc,hij]
      linarith
    · have hh := hm (le_of_not_gt hij)
      simp [rarc,hij]
      linarith
  · intro i j hij
    have he (k : Fin 14) : x k / (1000:ℝ) = r k := by
      dsimp [x]
      ring
    change 4 ≤ sqDist (x i / (1000:ℝ)) (x j / (1000:ℝ)) (Real.cos (rarc t i j))
    rw [he,he,CirclePacking21.NecessaryGeometry.cos_arc]
    exact hsep i j hij

#print axioms lower14_of_boxes


/-- First genuine 14-disk profile: ten consecutive walls, four
consecutive cores. The exported trace has five splits and six cycle
leaves; the proof checks each path using the exact corner predicate. -/
def pilotWalls14 : Finset (Fin 14) := {0,1,2,3,4,5,6,7,8,9}

def pilotEvents14 : List (Event 14 (Rule 14)) :=
  [.split 10 1052,
   .split 11 1052,
   .reject (.cycle 9 [(10,0),(11,251013509),(2,0),(3,61343792),(4,61343792),(5,61343792),(6,61343792),(7,61343792),(8,61343792),(9,61343792)]),
   .split 12 1052,
   .reject (.cycle 9 [(10,0),(12,251013509),(2,0),(3,61343792),(4,61343792),(5,61343792),(6,61343792),(7,61343792),(8,61343792),(9,61343792)]),
   .reject (.cycle 12 [(0,0),(1,61343792),(2,61343792),(3,61343792),(4,61343792),(5,61343792),(6,61343792),(7,61343792),(8,61343792),(9,61343792),(11,0),(12,99006300)]),
   .split 11 1052,
   .split 12 1052,
   .reject (.cycle 9 [(11,0),(12,251013509),(2,0),(3,61343792),(4,61343792),(5,61343792),(6,61343792),(7,61343792),(8,61343792),(9,61343792)]),
   .reject (.cycle 12 [(0,0),(1,61343792),(2,61343792),(3,61343792),(4,61343792),(5,61343792),(6,61343792),(7,61343792),(8,61343792),(9,61343792),(10,0),(12,99006300)]),
   .reject (.cycle 11 [(0,0),(1,61343792),(2,61343792),(3,61343792),(4,61343792),(5,61343792),(6,61343792),(7,61343792),(8,61343792),(9,61343792),(10,0),(11,99006300)])]

theorem pilotChecked14 :
    runEvents (reject 1000) (fun _ _ => false) (fun _ => false)
      (fun _ _ _ _ => false) pilotEvents14 [root14 pilotWalls14] = some [] := by
  decide +kernel

theorem pilotExcluded14 : ¬ HasPoint (Feasible 1000) (root14 pilotWalls14) := by
  intro hp
  have hh := stream_exclusion 1000 pilotEvents14 [root14 pilotWalls14] []
    pilotChecked14 ⟨root14 pilotWalls14,by simp,hp⟩
  simp at hh

#print axioms pilotChecked14
#print axioms pilotExcluded14


/-- Binary layer masks modulo the dihedral action. The enumeration
below is over the finite combinatorial indices, not over packings. -/
def mask14 (v : Fin 14 → Bool) : Finset (Fin 14) :=
  Finset.univ.filter fun i => v i

def bits14 (m : ℕ) (i : Fin 14) : Bool := m.testBit i.val

def maskCode14 (s : Finset (Fin 14)) : ℕ :=
  ∑ i ∈ s, 2^i.val

theorem maskCode14_lt (s : Finset (Fin 14)) : maskCode14 s < 16384 := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ s) (fun (i : Fin 14) _ _ => Nat.zero_le (2^i.val))
  have he : (∑ i : Fin 14, (2:ℕ)^i.val) = 16383 := by decide +kernel
  unfold maskCode14
  omega

/-- Convert a bit mask to the same set used by the radial root box. -/
def walls14 (m : ℕ) : Finset (Fin 14) := mask14 (bits14 m)

def rotate14 (a i : Fin 14) (rev : Bool) : Fin 14 :=
  ⟨(if rev then a.val+14-i.val else a.val+i.val)%14, Nat.mod_lt _ (by decide)⟩

def rotateMask14 (s : Finset (Fin 14)) (a : Fin 14) (rev : Bool) :
    Finset (Fin 14) :=
  Finset.univ.filter fun i => rotate14 a i rev ∈ s

def canon14 (m : ℕ) : Bool :=
  let s := walls14 m
  (List.ofFn fun a : Fin 14 => a).all fun a =>
    decide (m ≤ maskCode14 (rotateMask14 s a false)) &&
      decide (m ≤ maskCode14 (rotateMask14 s a true))

def canonical14 : List ℕ :=
  (List.range 16384).filter fun m =>
    decide (7 ≤ (walls14 m).card ∧ (walls14 m).card ≤ 10) && canon14 m

/-- Exact cardinality of the independent binary-mask enumeration. -/
theorem canonical14_count : canonical14.length = 385 := by decide +kernel

#print axioms maskCode14_lt
#print axioms canonical14_count


/-- Relabeling every center by the same rotation or reflection
preserves the radial feasibility predicate. -/
theorem rotation14_checked : ∀ (a : Fin 14) (rev : Bool),
    Function.Injective (rotate14 a · rev) ∧
    TerminalTransfer.wordWinding (rotate14 a · rev) 0 rev := by
  unfold Function.Injective TerminalTransfer.wordWinding
  decide +kernel

theorem feasible14_rotate (s : Finset (Fin 14)) (a : Fin 14) (rev : Bool)
    (h : HasPoint (Feasible 1000) (root14 s)) :
    HasPoint (Feasible 1000) (root14 (rotateMask14 s a rev)) := by
  obtain ⟨x,hx,t,ha,hs⟩ := h
  let e : Fin 14 → Fin 14 := fun i => rotate14 a i rev
  have he := (rotation14_checked a rev).1
  have hw := (rotation14_checked a rev).2
  refine ⟨fun i => x (e i),?_,TerminalTransfer.wordAngles t e 0 rev,?_,?_⟩
  · intro i
    simpa [root14,rotateMask14,e] using hx (e i)
  · intro i j hij
    rw [TerminalTransfer.wordAngles_arc t e 0 rev hw]
    cases rev
    · exact ha _ _ (fun h => hij (he h))
    · exact ha _ _ (fun h => hij (he h.symm))
  · intro i j hij
    rw [TerminalTransfer.wordAngles_arc t e 0 rev hw]
    cases rev
    · exact hs _ _ (fun h => hij (he h))
    · simp only [if_true]
      rw [sqDist_symm]
      exact hs _ _ (fun h => hij (he h.symm))

/-- The mask enumeration covers the entire finite set of layer
assignments. These conditions can be checked in independent numeric
shards; no statement about real packings is evaluated by decide. -/
def maskCoverage14 (m : ℕ) : Prop :=
  7 ≤ (walls14 m).card → (walls14 m).card ≤ 10 →
  ∃ (a : Fin 14) (rev : Bool),
    let k := maskCode14 (rotateMask14 (walls14 m) a rev)
    k ∈ canonical14 ∧ walls14 k = rotateMask14 (walls14 m) a rev

instance (m : ℕ) : Decidable (maskCoverage14 m) := by
  unfold maskCoverage14
  infer_instance

theorem lower14_of_canonical
    (hall : ∀ s : Finset (Fin 14), ∃ m < 16384, walls14 m = s)
    (hcover : ∀ m < 16384, maskCoverage14 m)
    (hex : ∀ m ∈ canonical14, ¬ HasPoint (Feasible 1000) (root14 (walls14 m))) :
    LowerBound 14 (1+(3312:ℝ)/1000) := by
  apply lower14_of_boxes
  intro s hmin hmax hp
  obtain ⟨m,hm,rfl⟩ := hall s
  obtain ⟨a,rev,hcan,he⟩ := hcover m hm hmin hmax
  apply hex _ hcan
  rw [he]
  exact feasible14_rotate _ a rev hp

#print axioms feasible14_rotate
#print axioms lower14_of_canonical

end CirclePacking21.SmallReplay
