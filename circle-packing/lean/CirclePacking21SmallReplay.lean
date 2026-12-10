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

/-- Explicit certificate manifest. Completeness is checked separately
against every possible mask, so its contents are not a trusted premise. -/
def canonical14 : List ℕ :=
  [127,191,223,239,255,319,351,367,375,379,381,383,415,431,439,443,447,463,471,479,
   495,511,575,607,623,631,635,637,639,671,687,695,699,701,703,719,727,731,733,735,
   743,747,751,755,759,763,765,767,799,815,823,827,831,847,855,859,863,871,879,887,
   891,895,911,919,927,943,951,959,975,991,1023,1119,1135,1143,1151,1183,1199,1207,1211,1213,
   1215,1231,1239,1243,1245,1247,1255,1259,1261,1263,1267,1269,1271,1273,1275,1277,1279,1311,1327,1335,
   1339,1341,1343,1359,1367,1371,1373,1375,1383,1387,1389,1391,1395,1397,1399,1403,1405,1407,1423,1431,
   1435,1437,1439,1447,1451,1453,1455,1459,1463,1467,1469,1471,1479,1483,1487,1491,1495,1499,1501,1503,
   1507,1511,1515,1519,1523,1527,1531,1533,1535,1591,1599,1615,1623,1627,1631,1639,1643,1647,1651,1655,
   1659,1663,1687,1691,1695,1703,1707,1711,1719,1723,1727,1735,1743,1751,1755,1759,1767,1775,1783,1787,
   1791,1823,1831,1839,1847,1855,1871,1879,1887,1903,1911,1919,1935,1951,1967,1983,2015,2351,2359,2367,
   2383,2391,2395,2397,2399,2407,2411,2413,2415,2419,2423,2427,2429,2431,2455,2459,2463,2471,2475,2479,
   2487,2491,2495,2511,2519,2527,2543,2559,2647,2651,2653,2655,2663,2667,2671,2679,2687,2711,2715,2719,
   2727,2731,2733,2735,2739,2741,2743,2747,2749,2751,2763,2765,2767,2771,2775,2779,2781,2783,2791,2795,
   2797,2799,2803,2805,2807,2811,2813,2815,2861,2863,2867,2871,2875,2877,2879,2895,2903,2907,2909,2911,
   2919,2923,2925,2927,2931,2935,2939,2941,2943,2967,2971,2973,2975,2983,2987,2991,2995,2999,3003,3005,
   3007,3023,3027,3031,3035,3039,3047,3051,3055,3059,3063,3067,3069,3279,3287,3291,3295,3303,3311,3327,
   3415,3419,3423,3431,3435,3439,3447,3451,3455,3483,3487,3503,3511,3515,3519,3535,3543,3551,3559,3567,
   3575,3579,3703,3711,3759,3767,3775,3807,3823,3831,3903,3935,3951,3999,5461,5463,5467,5471,5483,5487,
   5495,5503,5547,5551,5559,5563,5567,5591,5599,5615,5815,5823,5847,5851,5855,5871,5879,5883,5983,5999,
   6007,6063,7023,7031,7095]

/-- Exact cardinality of the independent binary-mask enumeration. -/
theorem canonical14_count : canonical14.length = 385 := by decide +kernel

#print axioms maskCode14_lt
#print axioms canonical14_count


/-- Relabeling every center by the same rotation or reflection
preserves the radial feasibility predicate. -/
theorem rotation14_checked : ∀ (a : Fin 14) (rev : Bool),
    Function.Injective (rotate14 a · rev) ∧
    CirclePacking21.NecessaryGeometry.TerminalTransfer.wordWinding (rotate14 a · rev) 0 rev := by
  unfold Function.Injective CirclePacking21.NecessaryGeometry.TerminalTransfer.wordWinding
  decide +kernel

theorem feasible14_rotate (s : Finset (Fin 14)) (a : Fin 14) (rev : Bool)
    (h : HasPoint (Feasible 1000) (root14 s)) :
    HasPoint (Feasible 1000) (root14 (rotateMask14 s a rev)) := by
  obtain ⟨x,hx,t,ha,hs⟩ := h
  let e : Fin 14 → Fin 14 := fun i => rotate14 a i rev
  have he := (rotation14_checked a rev).1
  have hw := (rotation14_checked a rev).2
  refine ⟨fun i => x (e i),?_,CirclePacking21.NecessaryGeometry.TerminalTransfer.wordAngles t e 0 rev,?_,?_⟩
  · intro i
    simpa [root14,rotateMask14,e] using hx (e i)
  · intro i j hij
    rw [CirclePacking21.NecessaryGeometry.TerminalTransfer.wordAngles_arc t e 0 rev hw]
    cases rev
    · exact ha _ _ (fun h => hij (he h))
    · exact ha _ _ (fun h => hij (he h.symm))
  · intro i j hij
    rw [CirclePacking21.NecessaryGeometry.TerminalTransfer.wordAngles_arc t e 0 rev hw]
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
  ∃ (k : ℕ), ∃ (a : Fin 14) (rev : Bool),
    k ∈ canonical14 ∧ walls14 k = rotateMask14 (walls14 m) a rev


theorem lower14_of_canonical
    (hall : ∀ s : Finset (Fin 14), ∃ m < 16384, walls14 m = s)
    (hcover : ∀ m < 16384, maskCoverage14 m)
    (hex : ∀ m ∈ canonical14, ¬ HasPoint (Feasible 1000) (root14 (walls14 m))) :
    LowerBound 14 (1+(3312:ℝ)/1000) := by
  apply lower14_of_boxes
  intro s hmin hmax hp
  obtain ⟨m,hm,rfl⟩ := hall s
  obtain ⟨k,a,rev,hcan,he⟩ := hcover m hm hmin hmax
  apply hex _ hcan
  rw [he]
  exact feasible14_rotate _ a rev hp

#print axioms feasible14_rotate
#print axioms lower14_of_canonical


/-- All layer subsets have a binary encoding. Injectivity follows
symbolically from equality of bits; equal finite cardinalities imply
surjectivity, without enumerating 2^14 subsets in the kernel. -/
theorem walls14_surjective : ∀ s : Finset (Fin 14), ∃ m < 16384, walls14 m = s := by
  let f : Fin 16384 → Finset (Fin 14) := fun m => walls14 m.val
  have hi : Function.Injective f := by
    intro a b h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 14
    · let j : Fin 14 := ⟨i,hi⟩
      have hh : j ∈ f a ↔ j ∈ f b := by rw [h]
      have hmem (z : Fin 16384) : j ∈ f z ↔ z.val.testBit i = true := by
        change j ∈ Finset.univ.filter (fun k : Fin 14 => z.val.testBit k.val = true) ↔ _
        constructor
        · intro hz
          exact (Finset.mem_filter.mp hz).2
        · intro hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
      have hbit := (hmem a).symm.trans (hh.trans (hmem b))
      cases ha : a.val.testBit i <;> cases hb : b.val.testBit i <;> simp_all
    · have hp : (2:ℕ)^14 ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt (by simpa using hp)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (by simpa using hp))]
  have hs : Function.Surjective f := by
    by_contra hn
    have hh := Fintype.card_lt_of_injective_not_surjective f hi hn
    norm_num [Fintype.card_finset] at hh
  intro s
  obtain ⟨m,hm⟩ := hs s
  exact ⟨m.val,m.isLt,hm⟩

abbrev MaskWitness14 := ℕ × Fin 14 × Bool

/-- Check one explicit witness, avoiding a search over 28 rotations
and avoiding recomputation of the entire canonical manifest. -/
def maskRowOK14 (m : ℕ) (w : MaskWitness14) : Prop :=
  (7 ≤ (walls14 m).card ∧ (walls14 m).card ≤ 10) →
    w.1 ∈ canonical14 ∧ ∀ i : Fin 14,
      bits14 w.1 i = bits14 m (rotate14 w.2.1 i w.2.2)

instance (m : ℕ) (w : MaskWitness14) : Decidable (maskRowOK14 m w) := by
  unfold maskRowOK14
  infer_instance

def maskBlockOK14 (base : ℕ) (ws : Array MaskWitness14) : Prop :=
  ∀ i : Fin ws.size, maskRowOK14 (base+i.val) ws[i]

instance (base : ℕ) (ws : Array MaskWitness14) : Decidable (maskBlockOK14 base ws) := by
  unfold maskBlockOK14
  infer_instance

theorem maskBlock_sound14 (base : ℕ) (ws : Array MaskWitness14)
    (h : maskBlockOK14 base ws) (m : ℕ)
    (hlo : base ≤ m) (hhi : m < base+ws.size) : maskCoverage14 m := by
  intro hmin hmax
  let i : Fin ws.size := ⟨m-base,by omega⟩
  have hh := h i
  have he : base+i.val = m := by dsimp [i]; omega
  rw [he] at hh
  obtain ⟨hk,hbits⟩ := hh ⟨hmin,hmax⟩
  refine ⟨ws[i].1,ws[i].2.1,ws[i].2.2,hk,?_⟩
  ext j
  simp only [walls14,mask14,rotateMask14,Finset.mem_filter,Finset.mem_univ,true_and]
  change bits14 ws[i].1 j = true ↔ bits14 m (rotate14 ws[i].2.1 j ws[i].2.2) = true
  rw [hbits j]

#print axioms walls14_surjective
#print axioms maskBlock_sound14


/-- Uniform root box for a smaller packing, with exact rational wall
radius and an outward rounded cap for the remaining centers. -/
def smallRoot {n : ℕ} (B Q : ℤ) (walls : Finset (Fin n)) : Box n :=
  ⟨fun i => if i ∈ walls then B else 0,
    fun i => if i ∈ walls then B else Q⟩

/-- A uniform lower-bound theorem. The only computational premise
is exclusion of the finite collection of layer boxes. The geometry
and the outward rounding are checked separately. -/
theorem lower_of_small_boxes {n M K : ℕ} (D B Q : ℤ) (a : ℚ) (l : ℝ)
    (hd : 0 < D) (hb : 2 < (B:ℝ)/D) (hM : 1 ≤ M)
    (ha : Table.validAngle ((B:ℚ)/D) ((B:ℚ)/D) a)
    (hpos : 0 < (a:ℝ))
    (hcap : 2*Real.pi < ((M+1:ℕ):ℝ)*(a:ℝ))
    (hl : LayerProjection.threshold ((B:ℝ)/D) < l)
    (hq : LayerProjection.threshold ((B:ℝ)/D) ≤ (Q:ℝ)/D)
    (hK : LowerBound (K+1) (1+l))
    (hex : ∀ s : Finset (Fin n), n-K ≤ s.card → s.card ≤ M →
      ¬ HasPoint (Feasible D) (smallRoot B Q s)) :
    LowerBound n (1+(B:ℝ)/D) := by
  intro R c hp
  by_contra! hR
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hp' : IsPacking (1+(((B:ℚ)/D:ℚ):ℝ)) c := by
    push_cast
    refine ⟨by linarith,?_,hp.2.2⟩
    intro i p hmem
    have hh := hp.2.1 i hmem
    rw [Metric.mem_closedBall] at hh ⊢
    linarith
  have hb' : 2 < (((B:ℚ)/D:ℚ):ℝ) := by push_cast; exact hb
  have hl' : LayerProjection.threshold (((B:ℚ)/D:ℚ):ℝ) < l := by
    push_cast
    exact hl
  obtain ⟨r,t,s,hmhi,hk,hcards,hmem,hcore,hm,ht,hsep⟩ :=
    SmallBounds.projected_counts (M:=M) (K:=K) ((B:ℚ)/D) a l
      hb' hM ha hpos hcap hl' hK c hp'
  apply hex s (by omega) hmhi
  let x : Fin n → ℝ := fun i => D*r i
  have hbox : InBox (smallRoot B Q s) x := by
    intro i
    by_cases hi : i ∈ s
    · have hh := (hmem i).mp hi
      push_cast at hh
      have hval : x i = (B:ℝ) := by dsimp [x]; rw [hh]; field_simp
      simp [smallRoot,hi,hval]
    · have hh := hcore i hi
      push_cast at hh
      have hupper := (le_div_iff₀ hd').mp (hh.2.trans hq)
      simp only [smallRoot,hi,if_false,Int.cast_zero,x]
      exact ⟨mul_nonneg hd'.le hh.1,by linarith⟩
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
    have he (k : Fin n) : x k / (D:ℝ) = r k := by
      dsimp [x]
      field_simp
    rw [he,he,CirclePacking21.NecessaryGeometry.cos_arc]
    exact hsep i j hij

/-- For the four archived prefix cutoffs, smaller already certified
bounds suffice for the core cap. In particular no circular assumption
about the 10--13 disk lower bounds is needed. -/
theorem lower10_of_boxes
    (hex : ∀ s : Finset (Fin 10), 7 ≤ s.card → s.card ≤ 8 →
      ¬ HasPoint (Feasible 1000000) (smallRoot 2813000 1391031 s)) :
    LowerBound 10 (1+(28130:ℝ)/10000) := by
  convert lower_of_small_boxes (n:=10) (M:=8) (K:=3)
    1000000 2813000 1391031 (72/100) (PrefixBounds.lowRad 4:ℝ)
    (by decide) (by norm_num) (by decide)
    (by norm_num [Table.validAngle,Cosine.poly38]) (by norm_num)
    (by norm_num; linarith [Real.pi_lt_d20])
    (by norm_num [LayerProjection.threshold,PrefixBounds.lowRad])
    (by norm_num [LayerProjection.threshold])
    PrefixBounds.lower_four hex using 1 <;> norm_num

theorem lower11_of_boxes
    (hex : ∀ s : Finset (Fin 11), 7 ≤ s.card → s.card ≤ 8 →
      ¬ HasPoint (Feasible 1000000) (smallRoot 2923800 1555718 s)) :
    LowerBound 11 (1+(29238:ℝ)/10000) := by
  convert lower_of_small_boxes (n:=11) (M:=8) (K:=4)
    1000000 2923800 1555718 (698132/1000000) (PrefixBounds.lowRad 5:ℝ)
    (by decide) (by norm_num) (by decide)
    (by norm_num [Table.validAngle,Cosine.poly38]) (by norm_num)
    (by norm_num; linarith [Real.pi_lt_d20])
    (by norm_num [LayerProjection.threshold,PrefixBounds.lowRad])
    (by norm_num [LayerProjection.threshold])
    PrefixBounds.lower_five hex using 1 <;> norm_num

theorem lower12_of_boxes
    (hex : ∀ s : Finset (Fin 12), 7 ≤ s.card → s.card ≤ 9 →
      ¬ HasPoint (Feasible 1000000) (smallRoot 3029600 1709294 s)) :
    LowerBound 12 (1+(30296:ℝ)/10000) := by
  convert lower_of_small_boxes (n:=12) (M:=9) (K:=5)
    1000000 3029600 1709294 (67/100) (PrefixBounds.lowRad 6:ℝ)
    (by decide) (by norm_num) (by decide)
    (by norm_num [Table.validAngle,Cosine.poly38]) (by norm_num)
    (by norm_num; linarith [Real.pi_lt_d20])
    (by norm_num [LayerProjection.threshold,PrefixBounds.lowRad])
    (by norm_num [LayerProjection.threshold])
    PrefixBounds.lower_six hex using 1 <;> norm_num

theorem lower13_of_boxes
    (hex : ∀ s : Finset (Fin 13), 8 ≤ s.card → s.card ≤ 9 →
      ¬ HasPoint (Feasible 1000000) (smallRoot 3236000 1999907 s)) :
    LowerBound 13 (1+(32360:ℝ)/10000) := by
  convert lower_of_small_boxes (n:=13) (M:=9) (K:=5)
    1000000 3236000 1999907 (62832/100000) (PrefixBounds.lowRad 6:ℝ)
    (by decide) (by norm_num) (by decide)
    (by norm_num [Table.validAngle,Cosine.poly38]) (by norm_num)
    (by norm_num; linarith [Real.pi_lt_d20])
    (by norm_num [LayerProjection.threshold,PrefixBounds.lowRad])
    (by norm_num [LayerProjection.threshold])
    PrefixBounds.lower_six hex using 1 <;> norm_num

#print axioms lower_of_small_boxes
#print axioms lower10_of_boxes
#print axioms lower11_of_boxes
#print axioms lower12_of_boxes
#print axioms lower13_of_boxes

end CirclePacking21.SmallReplay
