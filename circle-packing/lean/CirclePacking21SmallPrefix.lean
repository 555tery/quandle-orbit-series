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


end CirclePacking21.SmallReplay
