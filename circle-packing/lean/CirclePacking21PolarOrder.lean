import CirclePacking21LayerProjection
import CirclePacking21GeneralChains
import CirclePacking21LayerCounts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort

/-! Arbitrary Cartesian packings admit sorted polar coordinates.
No distinct-angle assumption; a zero radius is allowed. -/
namespace CirclePacking21.PolarOrder

open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.Geometry CirclePacking21.NecessaryGeometry
set_option maxHeartbeats 0

noncomputable def asComplex (p : Plane) : ℂ := ⟨p 0,p 1⟩

theorem point_asComplex (p : Plane) :
    point ‖asComplex p‖ (asComplex p).arg = p := by
  ext i
  fin_cases i
  · exact Complex.norm_mul_cos_arg (asComplex p)
  · exact Complex.norm_mul_sin_arg (asComplex p)

theorem radius_eq (p : Plane) : ‖asComplex p‖ = ‖p‖ := by
  rw [← point_norm ‖asComplex p‖ (asComplex p).arg (norm_nonneg _),point_asComplex]

/-- The permutation that sorts principal arguments keeps all centers
and all pair separations, including ties. -/
theorem sorted_polar {n : ℕ} (b : ℝ) (c : Fin n → Plane)
    (hb : 0 ≤ b) (hp : IsPacking (1+b) c) :
    ∃ e : Equiv.Perm (Fin n), ∃ r t : Fin n → ℝ,
      (∀ i, point (r i) (t i) = c (e i)) ∧
      (∀ i, 0 ≤ r i ∧ r i ≤ b) ∧
      Monotone t ∧
      (∀ i, -Real.pi < t i ∧ t i ≤ Real.pi) ∧
      (∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i))) := by
  let arg : Fin n → ℝ := fun i => (asComplex (c i)).arg
  let e := Tuple.sort arg
  let r : Fin n → ℝ := fun i => ‖asComplex (c (e i))‖
  let t : Fin n → ℝ := arg ∘ e
  have hre (i : Fin n) : point (r i) (t i) = c (e i) :=
    point_asComplex _
  obtain ⟨hcap,hsep⟩ := packing_coordinates hp
  refine ⟨e,r,t,hre,?_,Tuple.monotone_sort arg,?_,?_⟩
  · intro i
    refine ⟨norm_nonneg _,?_⟩
    have h := hcap (e i)
    rw [← hre i,point_sq] at h
    have hn : 0 ≤ r i := norm_nonneg _
    by_contra! hh
    have hprod := mul_pos (sub_pos.mpr hh) (show 0 < r i+b by linarith)
    nlinarith
  · intro i
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  · intro i j hij
    have h := hsep (e i) (e j) (fun he => hij (e.injective he))
    rw [← hre i,← hre j,point_dist] at h
    exact h

/-- Project the ordered centers of an arbitrary upstream packing.
This is the entry point for the original cyclic layer reduction. -/
theorem sorted_lifted {n : ℕ} (b : ℝ) (c : Fin n → Plane)
    (hb : 2 < b) (hB : b ≤ (Table.B:ℝ)) (hp : IsPacking (1+b) c) :
    ∃ e : Equiv.Perm (Fin n), ∃ r t u : Fin n → ℝ,
      (∀ i, point (r i) (t i) = c (e i)) ∧ Monotone t ∧
      (∀ i, -Real.pi < t i ∧ t i ≤ Real.pi) ∧
      (∀ i, 0 ≤ u i ∧ u i ≤ (Table.B:ℝ)) ∧
      (∀ i, if LayerProjection.threshold b ≤ r i then u i = (Table.B:ℝ)
        else u i = r i ∧ u i < (Table.q:ℝ)) ∧
      (∀ i j, i ≠ j → 4 ≤ sqDist (u i) (u j) (Real.cos (t j-t i))) := by
  obtain ⟨e,r,t,he,hr,hm,ht,hs⟩ := sorted_polar b c (by linarith) hp
  obtain ⟨u,hu,hq,hsep⟩ := LayerProjection.lifted_polar b r t hb hB hr hs
  exact ⟨e,r,t,u,he,hm,ht,hu,hq,hsep⟩

/-- Extend a finite monotone angle sequence to two revolutions.
Clamp outside the used range to the last extended value. -/
noncomputable def extTheta {L : ℕ} (hL : 0 < L) (t : Fin L → ℝ) (a : ℕ) : ℝ :=
  if h : a < L then t ⟨a,h⟩
  else if h : a < 2*L then t ⟨a-L,by omega⟩+2*Real.pi
  else t ⟨L-1,by omega⟩+2*Real.pi

noncomputable def extRadius {L : ℕ} (hL : 0 < L) (r : Fin L → ℝ) (a : ℕ) : ℝ :=
  if h : a < L then r ⟨a,h⟩
  else if h : a < 2*L then r ⟨a-L,by omega⟩
  else 0

theorem extTheta_first {L : ℕ} (hL : 0 < L) (t : Fin L → ℝ) (a : ℕ) (ha : a < L) :
    extTheta hL t a = t ⟨a,ha⟩ := by simp [extTheta,ha]

theorem extTheta_second {L : ℕ} (hL : 0 < L) (t : Fin L → ℝ) (a : ℕ)
    (ha : L ≤ a) (hb : a < 2*L) :
    extTheta hL t a = t ⟨a-L,by omega⟩+2*Real.pi := by
  simp [extTheta,not_lt.mpr ha,hb]

theorem extRadius_first {L : ℕ} (hL : 0 < L) (r : Fin L → ℝ) (a : ℕ) (ha : a < L) :
    extRadius hL r a = r ⟨a,ha⟩ := by simp [extRadius,ha]

theorem extRadius_second {L : ℕ} (hL : 0 < L) (r : Fin L → ℝ) (a : ℕ)
    (ha : L ≤ a) (hb : a < 2*L) :
    extRadius hL r a = r ⟨a-L,by omega⟩ := by
  simp [extRadius,not_lt.mpr ha,hb]

theorem ext_mono {L : ℕ} (hL : 0 < L) (t : Fin L → ℝ)
    (hs : Monotone t) (ht : ∀ i, -Real.pi < t i ∧ t i ≤ Real.pi) :
    Monotone (extTheta hL t) := by
  intro a b hab
  by_cases hb : b < L
  · rw [extTheta_first hL t a (by omega),extTheta_first hL t b hb]
    exact hs (by exact hab)
  · by_cases ha : a < L
    · rw [extTheta_first hL t a ha]
      have h₁ := (ht ⟨a,ha⟩).2
      by_cases hb' : b < 2*L
      · rw [extTheta_second hL t b (by omega) hb']
        have h₂ := (ht ⟨b-L,by omega⟩).1
        linarith
      · simp only [extTheta,dif_neg hb,dif_neg hb']
        have h₂ := (ht ⟨L-1,by omega⟩).1
        linarith
    · by_cases hb' : b < 2*L
      · rw [extTheta_second hL t a (by omega) (by omega),extTheta_second hL t b (by omega) hb']
        have h := hs (show (⟨a-L,by omega⟩ : Fin L) ≤ ⟨b-L,by omega⟩ by
          change a-L ≤ b-L
          omega)
        linarith
      · by_cases ha' : a < 2*L
        · rw [extTheta_second hL t a (by omega) ha']
          simp only [extTheta,dif_neg hb,dif_neg hb']
          have h := hs (show (⟨a-L,by omega⟩ : Fin L) ≤ ⟨L-1,by omega⟩ by
            change a-L ≤ L-1
            omega)
          linarith
        · simp [extTheta,ha,ha',hb,hb']

theorem ext_sep {L : ℕ} (hL : 0 < L) (r t : Fin L → ℝ)
    (hs : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i)))
    (a b : ℕ) (hab : a < b) (hgap : b < a+L) (hb : b < 2*L) :
    4 ≤ sqDist (extRadius hL r a) (extRadius hL r b)
      (Real.cos (extTheta hL t b-extTheta hL t a)) := by
  by_cases h₁ : b < L
  · have h₂ : a < L := by omega
    rw [extRadius_first hL r a h₂,extRadius_first hL r b h₁,
      extTheta_first hL t a h₂,extTheta_first hL t b h₁]
    apply hs
    intro he
    have hh := congrArg Fin.val he
    change a = b at hh
    omega
  · by_cases h₂ : a < L
    · rw [extRadius_first hL r a h₂,extRadius_second hL r b (by omega) hb,
        extTheta_first hL t a h₂,extTheta_second hL t b (by omega) hb]
      rw [show t ⟨b-L,by omega⟩+2*Real.pi-t ⟨a,h₂⟩ =
          (t ⟨b-L,by omega⟩-t ⟨a,h₂⟩)+2*Real.pi by ring,Real.cos_add_two_pi]
      apply hs
      intro he
      have hh := congrArg Fin.val he
      change a = b-L at hh
      omega
    · rw [extRadius_second hL r a (by omega) (by omega),extRadius_second hL r b (by omega) hb,
        extTheta_second hL t a (by omega) (by omega),extTheta_second hL t b (by omega) hb]
      rw [show t ⟨b-L,by omega⟩+2*Real.pi-(t ⟨a-L,by omega⟩+2*Real.pi) =
          t ⟨b-L,by omega⟩-t ⟨a-L,by omega⟩ by ring]
      apply hs
      intro he
      have hh := congrArg Fin.val he
      change a-L = b-L at hh
      omega

noncomputable def unroll {L : ℕ} (hL : 0 < L) (r t : Fin L → ℝ)
    (hm : Monotone t) (ht : ∀ i, -Real.pi < t i ∧ t i ≤ Real.pi)
    (hs : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i))) :
    GeneralChains.Order L where
  theta := extTheta hL t
  radius := extRadius hL r
  mono := ext_mono hL t hm ht
  theta_period := by
    intro a ha
    rw [extTheta_second hL t _ (by omega) (by omega),extTheta_first hL t a ha]
    congr 2
    apply Fin.ext
    simp
  radius_period := by
    intro a ha
    rw [extRadius_second hL r _ (by omega) (by omega),extRadius_first hL r a ha]
    congr 1
    apply Fin.ext
    simp
  sep := ext_sep hL r t hs


/-- The original layer transformation followed by the abstract physical
partition yields one of the six profiles, with every non-wall center
listed exactly once. The only smaller-packing hypothesis is explicit. -/
theorem packing_layers (b : ℝ) (c : Fin 21 → Plane)
    (hb : 2 < b) (hB : b ≤ (Table.B:ℝ))
    (hp : IsPacking (1+b) c)
    (h14 : LowerBound 14 (1+(3312:ℝ)/1000)) :
    ∃ p : GeneralChains.Order 21, ∃ m k : ℕ,
      8 ≤ m ∧ m ≤ 13 ∧ 8 ≤ k ∧ k ≤ 13 ∧ m+k = 21 ∧
      ∃ wall : Fin m → ℕ, ∃ core : Fin k → ℕ,
        (∀ i, wall i < 21) ∧ StrictMono wall ∧
        (∀ i, p.radius (wall i) = (Table.B:ℝ)) ∧
        (∀ i, core i < 21) ∧ StrictMono core ∧
        (∀ i, 0 ≤ p.radius (core i) ∧ p.radius (core i) ≤ (Table.q:ℝ)) ∧
        (∀ a : ℕ, a < 21 → (∀ j, core j ≠ a) → p.radius a = (Table.B:ℝ)) ∧
        (∀ i, (GeneralChains.arcWalls p (core i) (core i+21)).card = m) := by
  obtain ⟨e,r,t,u,he,hm,ht,hu,hq,hsep⟩ := sorted_lifted b c hb hB hp
  let p := unroll (by decide : 0 < 21) u t hm ht hsep
  have hfirst (i : Fin 21) : p.radius i.val = u i := by
    exact extRadius_first (by decide) u i.val i.isLt
  have hcore (i : Fin 21) (hi : u i ≠ (Table.B:ℝ)) :
      0 ≤ u i ∧ u i ≤ (Table.q:ℝ) := by
    have h := hq i
    split at h
    · exact False.elim (hi h)
    · exact ⟨(hu i).1,h.2.le⟩
  obtain ⟨s,hs,wall,hwl,hws,hw,core,hcl,hcs,hcn,hall⟩ :=
    LayerCounts.select_layers p
  have hwall := LayerCounts.wall_card p s (fun i hi => (hs i).mp hi)
  have hcores : (sᶜ : Finset (Fin 21)).card ≤ 13 := by
    apply LayerCounts.core_card u t _ _ hsep h14
    intro i hi
    apply hcore i
    intro hh
    exact (Finset.mem_compl.mp hi) ((hs i).mpr ((hfirst i).trans hh))
  obtain ⟨hm1,hm2,hk1,hk2,hmk⟩ := LayerCounts.profiles s hwall hcores
  refine ⟨p,s.card,(sᶜ : Finset (Fin 21)).card,hm1,hm2,hk1,hk2,hmk,
    wall,core,hwl,hws,hw,hcl,hcs,?_,hall,?_⟩
  · intro i
    let j : Fin 21 := ⟨core i,hcl i⟩
    have hj : p.radius (core i) = u j := hfirst j
    rw [hj]
    apply hcore j
    intro hh
    exact hcn i (hj.trans hh)
  · intro i
    exact LayerCounts.full_arc_count p s hs (core i) (hcl i) (hcn i)


/-- The actual original gap word of any packing is present in the
exhaustive composition list and satisfies the exact physical predicate
consumed by the original replay certificates. -/
theorem packing_word (b : ℝ) (c : Fin 21 → Plane)
    (hb : 2 < b) (hB : b ≤ (Table.B:ℝ))
    (hp : IsPacking (1+b) c)
    (h14 : LowerBound 14 (1+(3312:ℝ)/1000)) :
    ∃ m k : ℕ, 8 ≤ m ∧ m ≤ 13 ∧ 8 ≤ k ∧ k ≤ 13 ∧ m+k = 21 ∧
      ∃ w ∈ Composition.words k m, ∃ r : Fin k → ℝ,
        (∀ i, 0 ≤ r i ∧ r i ≤ (Table.q:ℝ)) ∧
        NecessaryGeometry.PhysicalWordFeasible w r := by
  obtain ⟨p,m,k,hm1,hm2,hk1,hk2,hmk,wall,core,hwl,hws,hw,hcl,hcs,hr,hall,hfull⟩ :=
    packing_layers b c hb hB hp h14
  have hk : 0 < k := by omega
  have hword := LayerCounts.gap_word hk 21 core hcl hcs
  rw [show 21-k = m by omega] at hword
  refine ⟨m,k,hm1,hm2,hk1,hk2,hmk,List.ofFn (LayerCounts.gaps hk 21 core),
    hword,fun i => p.radius (core i),hr,?_⟩
  exact LayerCounts.physical_word_of_order hk (by omega) (by omega)
    p core wall hcl hcs hwl hws hw hr hall hfull


/-- Global proof, before the seven surviving classes: every packing
in the cutoff range admits a feasible canonical representative.
The smaller-packing bound is explicit, as in packing_word. -/
theorem packing_canonical_word (b : ℝ) (c : Fin 21 → Plane)
    (hb : 2 < b) (hB : b ≤ (Table.B:ℝ))
    (hp : IsPacking (1+b) c)
    (h14 : LowerBound 14 (1+(3312:ℝ)/1000)) :
    ∃ m k : ℕ, 8 ≤ m ∧ m ≤ 13 ∧ 8 ≤ k ∧ k ≤ 13 ∧ m+k = 21 ∧
      ∃ w ∈ Composition.canonicalWords k m, ∃ r : Fin k → ℝ,
        (∀ i, 0 ≤ r i ∧ r i ≤ (Table.q:ℝ)) ∧
        NecessaryGeometry.PhysicalWordFeasible w r := by
  obtain ⟨m,k,hm1,hm2,hk1,hk2,hmk,w,hw,r,hr,hp'⟩ :=
    packing_word b c hb hB hp h14
  obtain ⟨v,hv,u,hu,hf⟩ :=
    NecessaryGeometry.TerminalTransfer.canonical_feasible ⟨hk1,hk2⟩ w hw r hr hp'
  exact ⟨m,k,hm1,hm2,hk1,hk2,hmk,v,hv,u,hu,hf⟩

/-- Consume the actual archive exclusions, without performing the
search in Lean. The only surviving profile has thirteen walls and
eight core disks. The list of seven surviving words is input data,
not a hypothesis that there are no other feasible classes. -/
theorem packing_surviving_word (b : ℝ) (c : Fin 21 → Plane)
    (hb : 2 < b) (hB : b ≤ (Table.B:ℝ))
    (hp : IsPacking (1+b) c)
    (h14 : LowerBound 14 (1+(3312:ℝ)/1000))
    (survivors : List (List ℕ))
    (hex : ∀ m k : ℕ, 8 ≤ m → m ≤ 13 → 8 ≤ k → k ≤ 13 → m+k = 21 →
      ∀ w ∈ Composition.canonicalWords k m,
        (m ≠ 13 ∨ w ∉ survivors) → NecessaryGeometry.PhysicalExclusion k w) :
    ∃ w ∈ survivors, w ∈ Composition.canonicalWords 8 13 ∧
      ∃ r : Fin 8 → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ (Table.q:ℝ)) ∧
        NecessaryGeometry.PhysicalWordFeasible w r := by
  obtain ⟨m,k,hm1,hm2,hk1,hk2,hmk,w,hw,r,hr,hp'⟩ :=
    packing_canonical_word b c hb hB hp h14
  have hm : m = 13 := by
    by_contra h
    exact hex m k hm1 hm2 hk1 hk2 hmk w hw (Or.inl h) r hr hp'
  have hmem : w ∈ survivors := by
    by_contra h
    exact hex m k hm1 hm2 hk1 hk2 hmk w hw (Or.inr h) r hr hp'
  have hk : k = 8 := by omega
  subst m
  subst k
  exact ⟨w,hmem,hw,r,hr,hp'⟩

#print axioms packing_canonical_word
#print axioms packing_surviving_word

#print axioms packing_word

#print axioms packing_layers

#print axioms point_asComplex
#print axioms sorted_polar
#print axioms sorted_lifted
#print axioms unroll

end CirclePacking21.PolarOrder
