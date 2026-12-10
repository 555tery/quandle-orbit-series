import CirclePacking21PolarOrder

/-! Reduce smaller lower-bound problems to low-dimensional radial
certificates. The proof uses the same projection and sorted polar
geometry as N=21, but does not import a smaller-packing oracle. -/
namespace CirclePacking21.SmallBounds

open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.Geometry CirclePacking21.NecessaryGeometry
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem outer_gaps_at {L m : ℕ} (p : GeneralChains.Order L) (b : ℝ) (w : Fin m → ℕ)
    (hm : 2 ≤ m) (hw : ∀ j, w j < L)
    (hs : StrictMono w) (hr : ∀ j, p.radius (w j) = b) :
    ∃ g : Fin m → ℝ,
      (∀ i, 0 ≤ g i ∧ 4 ≤ sqDist b b (Real.cos (g i))) ∧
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

/-- General perimeter count with any rational certified angle. -/
theorem wall_card_at {L M : ℕ} (p : GeneralChains.Order L)
    (b a : ℚ) (s : Finset (Fin L)) (hM : 1 ≤ M)
    (hr : ∀ i ∈ s, p.radius i.val = (b:ℝ))
    (ha : Table.validAngle b b a) (hpos : 0 < (a:ℝ))
    (hcap : 2*Real.pi < ((M+1:ℕ):ℝ)*(a:ℝ)) :
    s.card ≤ M := by
  classical
  by_contra! hbad
  let e := s.orderEmbOfFin (rfl : s.card = s.card)
  let w : Fin s.card → ℕ := fun i => (e i).val
  have hlt (i : Fin s.card) : w i < L := (e i).isLt
  have hmono : StrictMono w := by
    intro i j hij
    exact e.strictMono hij
  have hw (i : Fin s.card) : p.radius (w i) = (b:ℝ) :=
    hr (e i) (Finset.orderEmbOfFin_mem s rfl i)
  obtain ⟨g,hg,hs⟩ := outer_gaps_at p (b:ℝ) w (by omega) hlt hmono hw
  have hsum : (∑ _ : Fin s.card, (a:ℝ)) ≤ ∑ i, g i :=
    Finset.sum_le_sum (fun i _ => Table.validAngle_sound _ _ _ _ ha (hg i).1 (hg i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hcard : ((M+1:ℕ):ℝ) ≤ (s.card:ℝ) := by exact_mod_cast (show M+1 ≤ s.card by omega)
  have h := mul_le_mul_of_nonneg_right hcard hpos.le
  linarith

/-- Any already proved lower bound forbids that many projected cores
inside a strictly smaller center-radius cap. -/
theorem core_card_at {L K : ℕ} (r t : Fin L → ℝ) (s : Finset (Fin L))
    (q l : ℝ) (hq : 0 ≤ q) (hql : q < l)
    (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ q)
    (hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i)))
    (hK : LowerBound (K+1) (1+l)) : s.card ≤ K := by
  classical
  by_contra! hbad
  let e := s.orderEmbOfFin (rfl : s.card = s.card)
  let f : Fin (K+1) → Fin L := fun i => e ⟨i.val,by have h := i.isLt; omega⟩
  have hmem (i : Fin (K+1)) : f i ∈ s := Finset.orderEmbOfFin_mem s rfl _
  have hinj : Function.Injective f := by
    intro i j h
    have h' := e.injective h
    apply Fin.ext
    exact congrArg (fun x : Fin s.card => x.val) h'
  let c : Fin (K+1) → Plane := fun i => point (r (f i)) (t (f i))
  have hp : IsPacking (1+q) c := by
    apply packing_of_coordinates (by linarith)
    · intro i
      change centerSq (point (r (f i)) (t (f i))) ≤ _
      rw [point_sq]
      have hi := hr (f i) (hmem i)
      nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (add_nonneg hq hi.1)]
    · intro i j hij
      change 4 ≤ distanceSq (point (r (f i)) (t (f i)))
        (point (r (f j)) (t (f j)))
      rw [point_dist]
      exact hsep (f i) (f j) (fun h => hij (hinj h))
  have h := hK _ _ hp
  linarith

/-- Generic smaller-order projection. The classification is proved
from a smaller certified lower bound and a rational wall-angle bound. -/
theorem projected_counts {L M K : ℕ} (b a : ℚ) (l : ℝ)
    (hb : 2 < (b:ℝ)) (hM : 1 ≤ M)
    (ha : Table.validAngle b b a) (hpos : 0 < (a:ℝ))
    (hcap : 2*Real.pi < ((M+1:ℕ):ℝ)*(a:ℝ))
    (hl : LayerProjection.threshold (b:ℝ) < l)
    (hK : LowerBound (K+1) (1+l))
    (c : Fin L → Plane) (hp : IsPacking (1+(b:ℝ)) c) :
    ∃ r t : Fin L → ℝ, ∃ s : Finset (Fin L),
      s.card ≤ M ∧ (sᶜ : Finset (Fin L)).card ≤ K ∧
      s.card+(sᶜ : Finset (Fin L)).card = L ∧
      (∀ i, i ∈ s ↔ r i = (b:ℝ)) ∧
      (∀ i ∉ s, 0 ≤ r i ∧ r i ≤ LayerProjection.threshold (b:ℝ)) ∧
      Monotone t ∧ (∀ i, -Real.pi < t i ∧ t i ≤ Real.pi) ∧
      (∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i))) := by
  classical
  obtain ⟨_,u,t,_,hu,hm,ht,hs⟩ := PolarOrder.sorted_polar (b:ℝ) c (by linarith) hp
  let r := fun i => LayerProjection.project (b:ℝ) (u i)
  have hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i)) :=
    fun i j hij => LayerProjection.project_pair _ _ _ _ hb (hu i) (hu j) (hs i j hij)
  let s := (Finset.univ : Finset (Fin L)).filter (fun i => r i = (b:ℝ))
  have hmem (i : Fin L) : i ∈ s ↔ r i = (b:ℝ) := by simp [s]
  have hcore (i : Fin L) (hi : i ∉ s) :
      0 ≤ r i ∧ r i ≤ LayerProjection.threshold (b:ℝ) := by
    have hh : ¬ LayerProjection.threshold (b:ℝ) ≤ u i := by
      intro he
      apply hi
      exact (hmem i).mpr (by simp [r,LayerProjection.project,he])
    simpa [r,LayerProjection.project,hh] using And.intro (hu i).1 (le_of_lt (lt_of_not_ge hh))
  by_cases hL : 0 < L
  · let p := PolarOrder.unroll hL r t hm ht hsep
    have hw : s.card ≤ M := by
      apply wall_card_at p b a s hM _ ha hpos hcap
      intro i hi
      rw [show p.radius i.val = r i from PolarOrder.extRadius_first hL r _ i.isLt]
      exact (hmem i).mp hi
    have hc := core_card_at r t sᶜ (LayerProjection.threshold (b:ℝ)) l
      (LayerProjection.threshold_pos _ hb).le hl
      (fun i hi => hcore i (Finset.mem_compl.mp hi)) hsep hK
    exact ⟨r,t,s,hw,hc,by simp [Finset.card_compl]; have hh := Finset.card_le_univ s; simp at hh; omega,
      hmem,hcore,hm,ht,hsep⟩
  · have hzero : L = 0 := by omega
    subst L
    have hz : s.card = 0 := by simpa using (Finset.card_le_univ s)
    have hz' : (sᶜ : Finset (Fin 0)).card = 0 := by simpa using (Finset.card_le_univ (sᶜ : Finset (Fin 0)))
    exact ⟨r,t,s,by omega,by omega,by omega,hmem,hcore,hm,ht,hsep⟩

/-- The 4.312 lower bound required for N=21 reduces to only four
profiles: 7+7, 8+6, 9+5, 10+4. The inner bound is already formalized
for eight disks; the remaining exclusions are new obligations. -/
theorem layers14 (c : Fin 14 → Plane) (hp : IsPacking (1+(3312:ℝ)/1000) c) :
    ∃ r t : Fin 14 → ℝ, ∃ s : Finset (Fin 14),
      7 ≤ s.card ∧ s.card ≤ 10 ∧
      4 ≤ (sᶜ : Finset (Fin 14)).card ∧ (sᶜ : Finset (Fin 14)).card ≤ 7 ∧
      (∀ i, i ∈ s ↔ r i = (3312:ℝ)/1000) ∧
      (∀ i ∉ s, 0 ≤ r i ∧ r i ≤ LayerProjection.threshold ((3312:ℝ)/1000)) ∧
      Monotone t ∧ (∀ i, -Real.pi < t i ∧ t i ≤ Real.pi) ∧
      (∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i))) := by
  have hp' : IsPacking (1+((3312/1000:ℚ):ℝ)) c := by simpa using hp
  have hangle : Table.validAngle (3312/1000) (3312/1000) (61/100) := by
    norm_num [Table.validAngle,Cosine.poly38]
  have hsum : 2*Real.pi < ((10+1:ℕ):ℝ)*((61/100:ℚ):ℝ) := by
    norm_num
    linarith [Real.pi_lt_d20]
  have hth : LayerProjection.threshold ((3312/1000:ℚ):ℝ) < (PrefixBounds.lowRad 8:ℝ) := by
    norm_num [LayerProjection.threshold,PrefixBounds.lowRad]
  obtain ⟨r,t,s,hm,hk,hs,hmem,hcore,ht,hrange,hsep⟩ :=
    projected_counts (M:=10) (K:=7) (3312/1000) (61/100) (PrefixBounds.lowRad 8:ℝ)
      (by norm_num) (by decide) hangle (by norm_num) hsum hth PrefixBounds.lower_eight c hp'
  refine ⟨r,t,s,by omega,hm,by omega,hk,?_,?_,ht,hrange,hsep⟩
  · simpa using hmem
  · simpa using hcore

#print axioms wall_card_at
#print axioms core_card_at
#print axioms projected_counts
#print axioms layers14

end CirclePacking21.SmallBounds
