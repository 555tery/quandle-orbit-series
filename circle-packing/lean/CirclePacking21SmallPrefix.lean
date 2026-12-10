import CirclePacking21SmallReplay

namespace CirclePacking21.SmallReplay
open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.PruningGeometry CirclePacking21.Replay
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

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



/-- Binary masks for all smaller dimensions, not just fourteen. -/
def prefixWalls (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => m.testBit i.val

def prefixRotate {n : ℕ} (a i : Fin n) (rev : Bool) : Fin n :=
  ⟨(if rev then a.val+n-i.val else a.val+i.val)%n,
    Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem prefixWalls_surjective (n : ℕ) :
    ∀ s : Finset (Fin n), ∃ m < 2^n, prefixWalls n m = s := by
  let f : Fin (2^n) → Finset (Fin n) := fun m => prefixWalls n m.val
  have hi : Function.Injective f := by
    intro a b h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · let j : Fin n := ⟨i,hi⟩
      have hh : j ∈ f a ↔ j ∈ f b := by rw [h]
      have hmem (z : Fin (2^n)) : j ∈ f z ↔ z.val.testBit i = true := by
        change j ∈ Finset.univ.filter (fun k : Fin n => z.val.testBit k.val = true) ↔ _
        constructor
        · intro hz
          exact (Finset.mem_filter.mp hz).2
        · intro hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
      have hbit := (hmem a).symm.trans (hh.trans (hmem b))
      cases ha : a.val.testBit i <;> cases hb : b.val.testBit i <;> simp_all
    · have hp : (2:ℕ)^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hp),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hp)]
  have hs : Function.Surjective f := by
    by_contra hn
    have hh := Fintype.card_lt_of_injective_not_surjective f hi hn
    simp [Fintype.card_finset] at hh
  intro s
  obtain ⟨m,hm⟩ := hs s
  exact ⟨m.val,m.isLt,hm⟩

abbrev PrefixMaskWitness (n : ℕ) := ℕ × Fin n × Bool

def prefixMaskRowOK (n lo hi : ℕ) (manifest : List ℕ) (m : ℕ)
    (w : PrefixMaskWitness n) : Prop :=
  (lo ≤ (prefixWalls n m).card ∧ (prefixWalls n m).card ≤ hi) →
    w.1 ∈ manifest ∧ ∀ i : Fin n, w.1.testBit i.val =
      m.testBit (prefixRotate w.2.1 i w.2.2).val

instance (n lo hi : ℕ) (manifest : List ℕ) (m : ℕ) (w : PrefixMaskWitness n) :
    Decidable (prefixMaskRowOK n lo hi manifest m w) := by
  unfold prefixMaskRowOK
  infer_instance

def prefixMaskBlockOK (n lo hi : ℕ) (manifest : List ℕ) (base : ℕ)
    (ws : Array (PrefixMaskWitness n)) : Prop :=
  ∀ i : Fin ws.size, prefixMaskRowOK n lo hi manifest (base+i.val) ws[i]

instance (n lo hi : ℕ) (manifest : List ℕ) (base : ℕ) (ws : Array (PrefixMaskWitness n)) :
    Decidable (prefixMaskBlockOK n lo hi manifest base ws) := by
  unfold prefixMaskBlockOK
  infer_instance

def PrefixMaskCoverage (n lo hi : ℕ) (manifest : List ℕ) (m : ℕ) : Prop :=
  lo ≤ (prefixWalls n m).card → (prefixWalls n m).card ≤ hi →
  ∃ (k : ℕ) (a : Fin n) (rev : Bool), k ∈ manifest ∧
    ∀ i : Fin n, (i ∈ prefixWalls n k ↔ prefixRotate a i rev ∈ prefixWalls n m)

theorem prefixMaskBlock_sound (n lo hi : ℕ) (manifest : List ℕ) (base : ℕ)
    (ws : Array (PrefixMaskWitness n)) (h : prefixMaskBlockOK n lo hi manifest base ws)
    (m : ℕ) (hlo : base ≤ m) (hhi : m < base+ws.size) :
    PrefixMaskCoverage n lo hi manifest m := by
  intro hmin hmax
  let i : Fin ws.size := ⟨m-base,by omega⟩
  have hh := h i
  have he : base+i.val = m := by dsimp [i]; omega
  rw [he] at hh
  obtain ⟨hk,hbits⟩ := hh ⟨hmin,hmax⟩
  refine ⟨ws[i].1,ws[i].2.1,ws[i].2.2,hk,?_⟩
  intro j
  simp only [prefixWalls,Finset.mem_filter,Finset.mem_univ,true_and]
  change ws[i].1.testBit j.val = true ↔
    m.testBit (prefixRotate ws[i].2.1 j ws[i].2.2).val = true
  rw [hbits j]

/-- The complete finite-mask certificate implies exclusion of every
physical layer assignment, uniformly in the integer radial grid. -/
theorem prefix_exclusions {n lo hi : ℕ} (D B Q : ℤ) (manifest : List ℕ)
    (hrot : ∀ (a : Fin n) (rev : Bool),
      Function.Injective (prefixRotate a · rev) ∧
      ∀ anchor : Fin n, anchor.val = 0 →
        CirclePacking21.NecessaryGeometry.TerminalTransfer.wordWinding
          (prefixRotate a · rev) anchor rev)
    (hn : 0 < n)
    (hcover : ∀ m < 2^n, PrefixMaskCoverage n lo hi manifest m)
    (hex : ∀ k ∈ manifest, ¬ HasPoint (Feasible D) (smallRoot B Q (prefixWalls n k))) :
    ∀ s : Finset (Fin n), lo ≤ s.card → s.card ≤ hi →
      ¬ HasPoint (Feasible D) (smallRoot B Q s) := by
  intro s hmin hmax hp
  obtain ⟨m,hm,rfl⟩ := prefixWalls_surjective n s
  obtain ⟨k,a,rev,hk,hmem⟩ := hcover m hm hmin hmax
  apply hex k hk
  obtain ⟨x,hx,t,ha,hs⟩ := hp
  let e : Fin n → Fin n := fun i => prefixRotate a i rev
  let z : Fin n := ⟨0,hn⟩
  have he := (hrot a rev).1
  have hw := (hrot a rev).2 z rfl
  refine ⟨fun i => x (e i),?_,
    CirclePacking21.NecessaryGeometry.TerminalTransfer.wordAngles t e z rev,?_,?_⟩
  · intro i
    have hh := hx (e i)
    change ((if e i ∈ prefixWalls n m then B else 0 : ℤ):ℝ) ≤ x (e i) ∧
      x (e i) ≤ ((if e i ∈ prefixWalls n m then B else Q : ℤ):ℝ) at hh
    simpa only [smallRoot,hmem i,e] using hh
  · intro i j hij
    rw [CirclePacking21.NecessaryGeometry.TerminalTransfer.wordAngles_arc t e z rev hw]
    cases rev
    · exact ha _ _ (fun h => hij (he h))
    · exact ha _ _ (fun h => hij (he h.symm))
  · intro i j hij
    rw [CirclePacking21.NecessaryGeometry.TerminalTransfer.wordAngles_arc t e z rev hw]
    cases rev
    · exact hs _ _ (fun h => hij (he h))
    · simp only [if_true]
      rw [sqDist_symm]
      exact hs _ _ (fun h => hij (he h.symm))

#print axioms prefixWalls_surjective
#print axioms prefixMaskBlock_sound
#print axioms prefix_exclusions

end CirclePacking21.SmallReplay
