import CirclePacking21
import CirclePacking21PruningGeometry
import CirclePacking21PrefixBounds
import CirclePacking21MomentPacking

/-! Connect the certified angular interface to the physical core disks.
This isolates the remaining smaller-order lower bounds from the rest
of the geometry. -/
namespace CirclePacking21.NecessaryGeometry

open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.Geometry CirclePacking21.PruningGeometry
open CirclePacking21.ReplayRules
open scoped BigOperators
set_option maxHeartbeats 0

local notation "B" => (CirclePacking21.Table.B : ℝ)
local notation "q" => (CirclePacking21.Table.q : ℝ)

noncomputable def point (r t : ℝ) : Plane := !₂[r*Real.cos t,r*Real.sin t]

theorem point_sq (r t : ℝ) : centerSq (point r t) = r^2 := by
  change (r*Real.cos t)^2+(r*Real.sin t)^2 = r^2
  calc
    _ = r^2*(Real.sin t^2+Real.cos t^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem point_norm (r t : ℝ) (hr : 0 ≤ r) : ‖point r t‖ = r := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  change Real.sqrt (centerSq (point r t)) = r
  rw [point_sq,Real.sqrt_sq_eq_abs,abs_of_nonneg hr]

theorem point_dist (r s a b : ℝ) :
    distanceSq (point r a) (point s b) = sqDist r s (Real.cos (b-a)) := by
  change (r*Real.cos a-s*Real.cos b)^2+(r*Real.sin a-s*Real.sin b)^2 = _
  rw [Real.cos_sub]
  unfold sqDist
  calc
    _ = r^2*(Real.sin a^2+Real.cos a^2)+
        s^2*(Real.sin b^2+Real.cos b^2)-
        2*r*s*(Real.cos b*Real.cos a+Real.sin b*Real.sin a) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,Real.sin_sq_add_cos_sq]; ring

theorem cos_arc {n : ℕ} (t : Fin n → ℝ) (i j : Fin n) :
    Real.cos (rarc t i j) = Real.cos (t j-t i) := by
  by_cases h : j < i
  · simp only [rarc,h,if_true,Real.cos_add_two_pi]
  · simp [rarc,h]

noncomputable def centers {n : ℕ} (N : ℕ) (x t : Fin n → ℝ) (i : Fin n) : Plane :=
  point (CoarseTable.rad N (x i)) (t i)

theorem centers_packing {n N m : ℕ} {C : Fin n → Fin n → ℕ}
    {x t : Fin n → ℝ} (hg : Angular N m C x t) :
    IsPacking (1+B) (centers N x t) := by
  have hB : 0 ≤ B := by norm_num [CirclePacking21.Table.B]
  apply packing_of_coordinates (by linarith)
  · intro i
    change centerSq (point _ _) ≤ _
    rw [point_sq]
    have h := hg.cap i
    nlinarith
  · intro i j hne
    change 4 ≤ distanceSq (point _ _) (point _ _)
    rw [point_dist,← cos_arc]
    exact hg.pair i j hne

/-- The original prefix tests apply to any selected subset, not just
to a sorted list of upper endpoints. -/
theorem prefix_radius {n N m : ℕ} {C : Fin n → Fin n → ℕ}
    {x t : Fin n → ℝ} (hg : Angular N m C x t)
    (s : Finset (Fin n)) (hs : s.Nonempty) (l : ℝ)
    (hl : LowerBound s.card (1+l)) :
    ∃ i ∈ s, l ≤ CoarseTable.rad N (x i) := by
  classical
  by_contra! hn
  let c := centers N x t
  let e := s.equivFin.symm
  let d : Fin s.card → Plane := fun j => c (e j).val
  have hsep : ∀ i j : Fin s.card, i ≠ j →
      Disjoint (Metric.ball (d i) 1) (Metric.ball (d j) 1) := by
    intro i j hij
    apply (centers_packing hg).2.2
    intro h
    exact hij (e.injective (Subtype.ext h))
  have hcard : 0 < s.card := Finset.card_pos.mpr hs
  have hne : (Finset.univ : Finset (Fin s.card)).Nonempty :=
    ⟨⟨0,hcard⟩,Finset.mem_univ _⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖d j‖) hne
  have hcap : ∀ i, ‖d i‖ ≤ ‖d j‖ := fun i => hmax i (Finset.mem_univ _)
  have h := PrefixBounds.cap_lower d ‖d j‖ l (norm_nonneg _) hcap hsep hl
  have he : ‖d j‖ = CoarseTable.rad N (x (e j).val) :=
    point_norm _ _ (rad_nonneg hg _)
  rw [he] at h
  exact (not_lt_of_ge h) (hn _ (e j).property)

theorem prefix_moment {n N m : ℕ} {C : Fin n → Fin n → ℕ}
    {x t : Fin n → ℝ} (hg : Angular N m C x t)
    (s : Finset (Fin n)) :
    (s.card:ℝ)*((s.card:ℝ)-1)/2 ≤ ∑ i ∈ s, (CoarseTable.rad N (x i))^2 := by
  classical
  let c := centers N x t
  let e := s.equivFin.symm
  let d : Fin s.card → Plane := fun j => c (e j).val
  have hsep : ∀ i j : Fin s.card, i ≠ j →
      Disjoint (Metric.ball (d i) 1) (Metric.ball (d j) 1) := by
    intro i j hij
    apply (centers_packing hg).2.2
    intro h
    exact hij (e.injective (Subtype.ext h))
  have h := MomentPacking.packing_moment d hsep
  have he : (∑ j, ‖d j‖^2) =
      ∑ i ∈ s, (CoarseTable.rad N (x i))^2 := by
    calc
      _ = ∑ j : Fin s.card, (CoarseTable.rad N (x (e j).val))^2 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [show ‖d j‖ = CoarseTable.rad N (x (e j).val) from
          point_norm _ _ (rad_nonneg hg _)]
      _ = ∑ j : s, (CoarseTable.rad N (x j.val))^2 := by
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := Finset.sum_coe_sort s (fun i => (CoarseTable.rad N (x i))^2)
  rwa [he] at h

/-- The origin move retains the entire angular witness, including
the full-turn chains needed for the archived wall-cap test. -/
theorem origin {n N m : ℕ} {C : Fin n → Fin n → ℕ}
    {x t : Fin n → ℝ} (hg : Angular N m C x t) (i : Fin n)
    (hfar : ∀ j, j ≠ i → 2 ≤ CoarseTable.rad N (x j)) :
    Angular N m C (Function.update x i 0) t := by
  have hz : CoarseTable.rad N (Function.update x i 0 i) = 0 := by
    simp [CoarseTable.rad]
  have hy (j : Fin n) (hj : j ≠ i) :
      CoarseTable.rad N (Function.update x i 0 j) = CoarseTable.rad N (x j) := by
    simp [Function.update_of_ne hj]
  have hB := OriginalPruning.B_ge_two
  refine ⟨?_,?_,hg.gap,?_,?_,?_,hg.outer⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp
    · simpa [Function.update_of_ne hj] using hg.nonneg j
  · intro j
    by_cases hj : j = i
    · subst j
      rw [hz]
      nlinarith
    · rw [hy j hj]
      exact hg.cap j
  · intro a b hab
    by_cases ha : a = i
    · subst a
      rw [hz,hy b (Ne.symm hab)]
      exact OriginalPruning.zero_sep_left _ _ (hfar b (Ne.symm hab))
    · by_cases hb : b = i
      · subst b
        rw [hy a ha,hz]
        exact OriginalPruning.zero_sep_right _ _ (hfar a ha)
      · rw [hy a ha,hy b hb]
        exact hg.pair a b hab
  · intro a b hab hC
    obtain ⟨ch⟩ := hg.chain a b hab hC
    refine ⟨⟨ch.first,ch.last,ch.middle,ch.first_nonneg,ch.last_nonneg,
      ch.middle_nonneg,?_,?_,ch.middle_sep,ch.sum_le⟩⟩
    · by_cases ha : a = i
      · subst a
        rw [hz]
        exact OriginalPruning.zero_sep_left _ _ hB
      · rw [hy a ha]
        exact ch.first_sep
    · by_cases hb : b = i
      · subst b
        rw [hz]
        exact OriginalPruning.zero_sep_left _ _ hB
      · rw [hy b hb]
        exact ch.last_sep
  · intro a
    obtain ⟨ch⟩ := hg.full a
    refine ⟨⟨ch.first,ch.last,ch.middle,ch.first_nonneg,ch.last_nonneg,
      ch.middle_nonneg,?_,?_,ch.middle_sep,ch.sum_le⟩⟩
    · by_cases ha : a = i
      · subst a
        rw [hz]
        exact OriginalPruning.zero_sep_left _ _ hB
      · rw [hy a ha]
        exact ch.first_sep
    · by_cases ha : a = i
      · subst a
        rw [hz]
        exact OriginalPruning.zero_sep_left _ _ hB
      · rw [hy a ha]
        exact ch.last_sep

def Feasible {n : ℕ} (N : ℕ) (p : Params n) (x : Fin n → ℝ) : Prop :=
  ∃ t : Fin n → ℝ, Angular N p.m p.C x t

/-- One theorem supplies every field of the pruning verifier. All
table and rounding conditions are explicit. The only external packing
bounds used are the prefix lower bounds listed in hprefix. -/
theorem necessary {n : ℕ} (N : ℕ) (p : Params n)
    (h : Table.HTable) (d : Table.DTable)
    (hh : ∀ e ∈ h, CoarseTable.wallOK N e)
    (hd : ∀ e ∈ d, CoarseTable.pairOK N e)
    (hH : p.H = CoarseTable.H h) (hD : p.D = CoarseTable.D d)
    (ha : Table.validAngle Table.B Table.B (CoarseTable.angle p.alpha))
    (hT : (100000000:ℝ)*(2*Real.pi) ≤ (p.tau:ℝ))
    (hs : 0 < q/N)
    (hpair : ((p.pairMin-1:ℤ):ℝ)*(q/N) < 2)
    (horigin : 2 ≤ (p.pairMin:ℝ)*(q/N))
    (hmoment : ∀ k ≤ n, ((p.moment k-1:ℤ):ℝ)*(q/N)^2 <
      (k:ℝ)*((k:ℝ)-1)/2)
    (hprefix : ∀ k, 0 < k → k ≤ n → ∃ l : ℝ,
      LowerBound k (1+l) ∧ ((p.radGrid k-1:ℤ):ℝ)*(q/N) < l) :
    Necessary p (Feasible N p) := by
  constructor
  · rintro x ⟨t,hg⟩
    exact hg.nonneg
  · rintro x ⟨t,hg⟩ i j hne
    exact PruningGeometry.triangle hg p.pairMin hpair i j hne
  · rintro x ⟨t,hg⟩ s hne
    have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
    obtain ⟨l,hl,hr⟩ := hprefix s.card (Finset.card_pos.mpr hne) hc
    obtain ⟨i,hi,hri⟩ := prefix_radius hg s hne l hl
    refine ⟨i,hi,?_⟩
    unfold CoarseTable.rad at hri
    by_contra! hb
    have ht := mul_le_mul_of_nonneg_right hb hs.le
    nlinarith
  · rintro x ⟨t,hg⟩ s
    have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
    have hm := prefix_moment hg s
    have hscale : (∑ i ∈ s, (CoarseTable.rad N (x i))^2) =
        (q/N)^2 * ∑ i ∈ s, (x i)^2 := by
      simp only [CoarseTable.rad,mul_pow,Finset.mul_sum]
    rw [hscale] at hm
    by_contra! hb
    have ht := mul_le_mul_of_nonneg_left hb (sq_nonneg (q/N))
    linarith [hmoment s.card hc]
  · rintro x ⟨t,hg⟩ i hi
    refine ⟨t,origin hg i ?_⟩
    intro j hj
    unfold CoarseTable.rad
    have ht := mul_le_mul_of_nonneg_left (hi j hj) hs.le
    linarith
  · rintro x ⟨t,hg⟩
    exact PruningGeometry.angles N p h d hh hd hH hD ha hT x t hg



theorem necessary_of_valid {n : ℕ} (N : ℕ) (p : Params n)
    (hh : ∀ i, Table.validAngle (CoarseTable.radius N (max 0 i))
      Table.B (CoarseTable.angle (p.H i)))
    (hd : ∀ i j, Table.validAngle (CoarseTable.radius N (max 0 i))
      (CoarseTable.radius N (max 0 j)) (CoarseTable.angle (p.D i j)))
    (ha : Table.validAngle Table.B Table.B (CoarseTable.angle p.alpha))
    (hT : (100000000:ℝ)*(2*Real.pi) ≤ (p.tau:ℝ))
    (hs : 0 < q/N)
    (hpair : ((p.pairMin-1:ℤ):ℝ)*(q/N) < 2)
    (horigin : 2 ≤ (p.pairMin:ℝ)*(q/N))
    (hmoment : ∀ k ≤ n, ((p.moment k-1:ℤ):ℝ)*(q/N)^2 <
      (k:ℝ)*((k:ℝ)-1)/2)
    (hprefix : ∀ k, 0 < k → k ≤ n → ∃ l : ℝ,
      LowerBound k (1+l) ∧ ((p.radGrid k-1:ℤ):ℝ)*(q/N) < l) :
    Necessary p (Feasible N p) := by
  constructor
  · rintro x ⟨t,hg⟩
    exact hg.nonneg
  · rintro x ⟨t,hg⟩ i j hne
    exact PruningGeometry.triangle hg p.pairMin hpair i j hne
  · rintro x ⟨t,hg⟩ s hne
    have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
    obtain ⟨l,hl,hr⟩ := hprefix s.card (Finset.card_pos.mpr hne) hc
    obtain ⟨i,hi,hri⟩ := prefix_radius hg s hne l hl
    refine ⟨i,hi,?_⟩
    unfold CoarseTable.rad at hri
    by_contra! hb
    have ht := mul_le_mul_of_nonneg_right hb hs.le
    nlinarith
  · rintro x ⟨t,hg⟩ s
    have hc : s.card ≤ n := by simpa using Finset.card_le_univ s
    have hm := prefix_moment hg s
    have hscale : (∑ i ∈ s, (CoarseTable.rad N (x i))^2) =
        (q/N)^2 * ∑ i ∈ s, (x i)^2 := by
      simp only [CoarseTable.rad,mul_pow,Finset.mul_sum]
    rw [hscale] at hm
    by_contra! hb
    have ht := mul_le_mul_of_nonneg_left hb (sq_nonneg (q/N))
    linarith [hmoment s.card hc]
  · rintro x ⟨t,hg⟩ i hi
    refine ⟨t,origin hg i ?_⟩
    intro j hj
    unfold CoarseTable.rad
    have ht := mul_le_mul_of_nonneg_left (hi j hj) hs.le
    linarith
  · rintro x ⟨t,hg⟩
    exact PruningGeometry.angles_of_valid N p hh hd ha hT x t hg



/-- A profile's geometric statement depends only on its gap word,
not on the sparse tables chosen to replay an individual search. -/
def WordFeasible {n : ℕ} (N : ℕ) (c : List ℕ) (x : Fin n → ℝ) : Prop :=
  ∃ t : Fin n → ℝ,
    Angular N c.sum (fun i j : Fin n => cyclicCount c i.val j.val) x t

theorem word_feasible_iff {n : ℕ} (N : ℕ) (c : List ℕ) (p : Params n)
    (h : profileOK c p) (x : Fin n → ℝ) :
    WordFeasible N c x ↔ Feasible N p x := by
  obtain ⟨_,hm,_,_,_,_,hC⟩ := h
  have he : p.C = fun i j : Fin n => cyclicCount c i.val j.val := by
    funext i j
    exact hC i j
  unfold WordFeasible Feasible
  rw [hm,he]


/-- A chunk can use its own small certified angle table. Every such
parameter record denotes exactly the same feasible word, so adjacent
chunks can compose without sharing or copying a large table. -/
theorem word_necessary {n : ℕ} (N : ℕ) (c : List ℕ) (p : Params n)
    (hc : profileOK c p) (h : Necessary p (Feasible N p)) :
    Necessary p (WordFeasible N c) := by
  have he : WordFeasible N c = Feasible N p := by
    funext x
    exact propext (word_feasible_iff N c p hc x)
  rw [he]
  exact h

#print axioms word_necessary

/-- The replay parameters need only lower-bound the directed counts
of the actual word. Keep the actual word predicate throughout the
origin-replacement step. -/
theorem necessary_of_valid_word {n : ℕ} (N : ℕ) (p : Params n)
    (c : List ℕ) (hm : p.m = c.sum)
    (hC : ∀ i j : Fin n, p.C i j ≤ cyclicCount c i.val j.val)
    (ha0 : 0 ≤ p.alpha)
    (hh : ∀ i, Table.validAngle (CoarseTable.radius N (max 0 i))
      Table.B (CoarseTable.angle (p.H i)))
    (hd : ∀ i j, Table.validAngle (CoarseTable.radius N (max 0 i))
      (CoarseTable.radius N (max 0 j)) (CoarseTable.angle (p.D i j)))
    (ha : Table.validAngle Table.B Table.B (CoarseTable.angle p.alpha))
    (hT : (100000000:ℝ)*(2*Real.pi) ≤ (p.tau:ℝ))
    (hs : 0 < q/N)
    (hpair : ((p.pairMin-1:ℤ):ℝ)*(q/N) < 2)
    (horigin : 2 ≤ (p.pairMin:ℝ)*(q/N))
    (hmoment : ∀ k ≤ n, ((p.moment k-1:ℤ):ℝ)*(q/N)^2 <
      (k:ℝ)*((k:ℝ)-1)/2)
    (hprefix : ∀ k, 0 < k → k ≤ n → ∃ l : ℝ,
      LowerBound k (1+l) ∧ ((p.radGrid k-1:ℤ):ℝ)*(q/N) < l) :
    Necessary p (WordFeasible N c) := by
  let C : Fin n → Fin n → ℕ := fun i j => cyclicCount c i.val j.val
  let p' : Params n := {p with C := C}
  have h : Necessary p' (Feasible N p') :=
    necessary_of_valid N p' hh hd ha hT hs hpair horigin hmoment hprefix
  have he : Feasible N p' = WordFeasible N c := by
    funext x
    simp only [Feasible, WordFeasible, p', C, hm]
  rw [he] at h
  exact necessary_weaken_counts p C _ hC ha0 h

#print axioms necessary_of_valid_word

/-- The initial grid box in the archived search is precisely [0,N]^n. -/
def initialBox (n N : ℕ) : CirclePacking21.Global.Box n :=
  ⟨fun _ => 0,fun _ => (N:ℤ)⟩

noncomputable def gridPoint {n : ℕ} (N : ℕ) (r : Fin n → ℝ) :
    Fin n → ℝ := fun i => r i / (q/N)

theorem grid_step_pos (N : ℕ) (hN : 0 < N) : 0 < q/N := by
  apply div_pos
  · norm_num [CirclePacking21.Table.q]
  · exact_mod_cast hN

/-- Every original core radius in [0,q] lies in the initial search box. -/
theorem gridPoint_in {n : ℕ} (N : ℕ) (hN : 0 < N)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ q) :
    CirclePacking21.Global.InBox (initialBox n N) (gridPoint N r) := by
  have hs := grid_step_pos N hN
  intro i
  simp only [initialBox,gridPoint,Int.cast_zero,Int.cast_natCast]
  refine ⟨div_nonneg (hr i).1 hs.le,(div_le_iff₀ hs).2 ?_⟩
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have he : (N:ℝ)*(q/N) = q := by field_simp
  rw [he]
  exact (hr i).2

theorem gridPoint_radius {n : ℕ} (N : ℕ) (hN : 0 < N)
    (r : Fin n → ℝ) (i : Fin n) :
    CoarseTable.rad N (gridPoint N r i) = r i := by
  unfold CoarseTable.rad gridPoint
  have hs := ne_of_gt (grid_step_pos N hN)
  calc
    (q/N)*(r i/(q/N)) = (r i/(q/N))*(q/N) := mul_comm _ _
    _ = r i := div_mul_cancel₀ _ hs

/-- An excluded certificate applies to the original gap word itself,
including arbitrary physical radii in its allowed core interval. -/
theorem word_excluded {n : ℕ} (N : ℕ) (c : List ℕ) (p : Params n)
    (h : profileOK c p)
    (hex : ¬ CirclePacking21.Replay.HasPoint (Feasible N p) (initialBox n N)) :
    ∀ r : Fin n → ℝ, 0 < N → (∀ i, 0 ≤ r i ∧ r i ≤ q) →
      ¬ WordFeasible N c (gridPoint N r) := by
  intro r hN hr hw
  exact hex ⟨gridPoint N r,gridPoint_in N hN r hr,
    (word_feasible_iff N c p h _).mp hw⟩


/-- The physical predicate used when combining certificates produced on
different integer grids. No assumption of a fixed grid resolution
enters the assembled statement. -/
def PhysicalWordFeasible {n : ℕ} (c : List ℕ) (r : Fin n → ℝ) : Prop :=
  WordFeasible 1 c (gridPoint 1 r)

theorem gridPoint_nonneg_iff {n : ℕ} (N : ℕ) (hN : 0 < N)
    (r : Fin n → ℝ) (i : Fin n) :
    0 ≤ gridPoint N r i ↔ 0 ≤ r i := by
  unfold gridPoint
  rw [le_div_iff₀ (grid_step_pos N hN),zero_mul]

theorem angular_grid_change {n m N M : ℕ} {C : Fin n → Fin n → ℕ}
    (hN : 0 < N) (hM : 0 < M) (r t : Fin n → ℝ)
    (h : Angular N m C (gridPoint N r) t) :
    Angular M m C (gridPoint M r) t := by
  constructor
  · intro i
    exact (gridPoint_nonneg_iff M hM r i).2
      ((gridPoint_nonneg_iff N hN r i).1 (h.nonneg i))
  · intro i
    simpa only [gridPoint_radius M hM,gridPoint_radius N hN] using h.cap i
  · exact h.gap
  · intro i j hij
    simpa only [gridPoint_radius M hM,gridPoint_radius N hN] using h.pair i j hij
  · intro i j hij hc
    simpa only [gridPoint_radius M hM,gridPoint_radius N hN] using h.chain i j hij hc
  · intro i
    simpa only [gridPoint_radius M hM,gridPoint_radius N hN] using h.full i
  · exact h.outer

theorem word_grid_iff {n : ℕ} (N : ℕ) (hN : 0 < N)
    (c : List ℕ) (r : Fin n → ℝ) :
    WordFeasible N c (gridPoint N r) ↔ PhysicalWordFeasible c r := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨t,angular_grid_change hN (by decide : 0 < 1) r t ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,angular_grid_change (by decide : 0 < 1) hN r t ht⟩

def PhysicalExclusion (n : ℕ) (c : List ℕ) : Prop :=
  ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ q) → ¬ PhysicalWordFeasible c r

theorem physical_excluded {n : ℕ} (N : ℕ) (hN : 0 < N)
    (c : List ℕ)
    (h : ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ q) →
      ¬ WordFeasible N c (gridPoint N r)) : PhysicalExclusion n c := by
  intro r hr hp
  exact h r hr ((word_grid_iff N hN c r).mpr hp)

#print axioms angular_grid_change
#print axioms word_grid_iff
#print axioms physical_excluded

#print axioms word_feasible_iff
#print axioms gridPoint_in
#print axioms gridPoint_radius
#print axioms word_excluded

/-! The original upper_cover reduces an eight-core terminal box by
deleting the origin, applying a cyclic shift/reflection, and scaling
the 1024-grid indices by 2^25. The target list must be the actual
seven-core localization roots. This section checks the integer
transfer without relying on the reported number of unique boxes. -/

namespace TerminalTransfer

open CirclePacking21.Global

def scaleFactor : ℤ := 33554432

def projectedBox (b : Box 8) (e : Fin 7 → Fin 8) : Box 7 :=
  ⟨fun i => scaleFactor*b.lo (e i),fun i => scaleFactor*b.hi (e i)⟩

noncomputable def projectedPoint (x : Fin 8 → ℝ) (e : Fin 7 → Fin 8) :
    Fin 7 → ℝ := fun i => (scaleFactor:ℝ)*x (e i)

theorem projected_in (b : Box 8) (x : Fin 8 → ℝ) (e : Fin 7 → Fin 8)
    (hx : InBox b x) : InBox (projectedBox b e) (projectedPoint x e) := by
  intro i
  change ((scaleFactor*b.lo (e i):ℤ):ℝ) ≤ (scaleFactor:ℝ)*x (e i) ∧
    (scaleFactor:ℝ)*x (e i) ≤ ((scaleFactor*b.hi (e i):ℤ):ℝ)
  push_cast
  exact ⟨mul_le_mul_of_nonneg_left (hx (e i)).1 (by norm_num [scaleFactor]),
    mul_le_mul_of_nonneg_left (hx (e i)).2 (by norm_num [scaleFactor])⟩

/-- The rescaling changes only the integer grid, not physical radii. -/
theorem projected_radius (x : Fin 8 → ℝ) (e : Fin 7 → Fin 8) (i : Fin 7) :
    Polar.rad (projectedPoint x e i) = CoarseTable.rad 1024 (x (e i)) := by
  unfold Polar.rad Polar.k projectedPoint CoarseTable.rad
  norm_num [scaleFactor,Table.grid]
  <;> ring


/-- Integer winding offset for the archived rotation or reflection. -/
def phase (e : Fin 7 → Fin 8) (rev : Bool) (i : Fin 7) : ℤ :=
  if rev then (if e 0 < e i then 1 else 0)
  else (if e i < e 0 then 1 else 0)

def windingOK (e : Fin 7 → Fin 8) (rev : Bool) : Prop :=
  ∀ i j : Fin 7,
    phase e rev j-phase e rev i+(if j < i then (1:ℤ) else 0) =
      (if rev then (if e i < e j then 1 else 0)
       else (if e j < e i then 1 else 0))

instance (e : Fin 7 → Fin 8) (rev : Bool) : Decidable (windingOK e rev) := by
  unfold windingOK
  infer_instance

noncomputable def relabelAngles (t : Fin 8 → ℝ) (e : Fin 7 → Fin 8)
    (rev : Bool) (i : Fin 7) : ℝ :=
  (if rev then -t (e i) else t (e i))+(phase e rev i:ℝ)*(2*Real.pi)

/-- Equality of the actual oriented arcs, not just equality modulo 2π. -/
theorem relabel_arc (t : Fin 8 → ℝ) (e : Fin 7 → Fin 8)
    (rev : Bool) (h : windingOK e rev) (i j : Fin 7) :
    Polar.arc (relabelAngles t e rev) i j =
      if rev then rarc t (e j) (e i) else rarc t (e i) (e j) := by
  have hw := h i j
  cases rev <;>
    by_cases hij : j < i <;>
    by_cases hab : e i < e j <;>
    by_cases hba : e j < e i <;>
    simp [hij,hab,hba] at hw <;>
    simp [Polar.arc,relabelAngles,rarc,hij,hab,hba] <;>
    have hr := congrArg (fun z : ℤ => (z:ℝ)) hw <;>
    push_cast at hr <;>
    have hp := congrArg (fun z : ℝ => z*(2*Real.pi)) hr <;>
    nlinarith only [hp]


structure Link (roots : List (Box 7)) where
  zero : Fin 8
  core : Fin 7 → Fin 8
  reversed : Bool
  target : Fin roots.length

/-- The map deletes exactly the specified origin and preserves the
directed wall counts of the canonical seven-core word (1,2,2,2,2,2,2),
with orientation reversal when indicated. -/
def linkOK (p : Params 8) (roots : List (Box 7))
    (b : Box 8) (l : Link roots) : Prop :=
  b.lo l.zero = 0 ∧ b.hi l.zero = 0 ∧
  (∀ i : Fin 7, l.core i ≠ l.zero) ∧
  (∀ i j : Fin 7, l.core i = l.core j → i = j) ∧
  (∀ i j : Fin 7,
    ((if l.reversed then p.C (l.core j) (l.core i)
      else p.C (l.core i) (l.core j) : ℕ):ℤ) = Table.arcCount i j) ∧
  windingOK l.core l.reversed ∧
  CirclePacking21.Global.inside (projectedBox b l.core) (roots.get l.target) = true

instance (p : Params 8) (roots : List (Box 7)) (b : Box 8) (l : Link roots) :
    Decidable (linkOK p roots b l) := by
  unfold linkOK
  infer_instance

theorem link_sound (p : Params 8) (roots : List (Box 7))
    (b : Box 8) (l : Link roots) (x : Fin 8 → ℝ)
    (h : linkOK p roots b l) (hx : InBox b x) :
    x l.zero = 0 ∧
    InBox (roots.get l.target) (projectedPoint x l.core) ∧
    (∀ i : Fin 7, Polar.rad (projectedPoint x l.core i) =
      CoarseTable.rad 1024 (x (l.core i))) := by
  obtain ⟨hl,hu,_,_,_,_,hbox⟩ := h
  have h0 := hx l.zero
  rw [hl,hu] at h0
  refine ⟨by exact le_antisymm (by simpa using h0.2) (by simpa using h0.1),
    CirclePacking21.Global.inside_sound _ _ _ hbox (projected_in b x l.core hx),?_⟩
  exact projected_radius x l.core

/-- Check a supplied archive link for every terminal box, in the exact
frontier order. Extra or missing links are rejected. -/
def linksOK (p : Params 8) (roots : List (Box 7)) :
    List (Box 8) → List (Link roots) → Bool
  | [], [] => true
  | b::bs, l::ls => decide (linkOK p roots b l) && linksOK p roots bs ls
  | _, _ => false

theorem links_sound (p : Params 8) (roots : List (Box 7))
    (bs : List (Box 8)) (ls : List (Link roots))
    (h : linksOK p roots bs ls = true) (b : Box 8) (hb : b ∈ bs) :
    ∃ l : Link roots, linkOK p roots b l := by
  induction bs generalizing ls with
  | nil => simp at hb
  | cons a as ih =>
    cases ls with
    | nil => simp [linksOK] at h
    | cons l ls =>
      have hh : decide (linkOK p roots a l) = true ∧
          linksOK p roots as ls = true := by
        simpa only [linksOK,Bool.and_eq_true] using h
      simp only [List.mem_cons] at hb
      rcases hb with rfl|hb
      · exact ⟨l,of_decide_eq_true hh.1⟩
      · exact ih ls hh.2 hb


/-- Reflection swaps the endpoint constraints. The middle angular
increments can retain their indices, since only their sum and
individual separation inequalities enter WallChain. -/
def reverseChain {r s g : ℝ} {k : ℕ} (ch : Polar.WallChain r s g k) :
    Polar.WallChain s r g k :=
  ⟨ch.last,ch.first,ch.middle,ch.last_nonneg,ch.first_nonneg,
    ch.middle_nonneg,ch.last_sep,ch.first_sep,ch.middle_sep,
    by linarith [ch.sum_le]⟩


/-- The same winding identity as the seven-core terminal transfer,
but before deleting any center. This is the rotation/reflection step
of the original global proof, independent of the grid. -/
def wordPhase {n : ℕ} (e : Fin n → Fin n) (a : Fin n)
    (rev : Bool) (i : Fin n) : ℤ :=
  if rev then (if e a < e i then 1 else 0)
  else (if e i < e a then 1 else 0)

def wordWinding {n : ℕ} (e : Fin n → Fin n) (a : Fin n) (rev : Bool) : Prop :=
  ∀ i j : Fin n,
    wordPhase e a rev j-wordPhase e a rev i+(if j < i then (1:ℤ) else 0) =
      (if rev then (if e i < e j then 1 else 0)
       else (if e j < e i then 1 else 0))

noncomputable def wordAngles {n : ℕ} (t : Fin n → ℝ) (e : Fin n → Fin n)
    (a : Fin n) (rev : Bool) (i : Fin n) : ℝ :=
  (if rev then -t (e i) else t (e i))+(wordPhase e a rev i:ℝ)*(2*Real.pi)

theorem wordAngles_arc {n : ℕ} (t : Fin n → ℝ) (e : Fin n → Fin n)
    (a : Fin n) (rev : Bool) (h : wordWinding e a rev) (i j : Fin n) :
    rarc (wordAngles t e a rev) i j =
      if rev then rarc t (e j) (e i) else rarc t (e i) (e j) := by
  have hw := h i j
  cases rev <;>
    by_cases hij : j < i <;>
    by_cases hab : e i < e j <;>
    by_cases hba : e j < e i <;>
    simp [hij,hab,hba] at hw <;>
    simp [wordAngles,rarc,hij,hab,hba] <;>
    have hr := congrArg (fun z : ℤ => (z:ℝ)) hw <;>
    push_cast at hr <;>
    have hp := congrArg (fun z : ℝ => z*(2*Real.pi)) hr <;>
    nlinarith only [hp]

/-- A rotation/reflection preserving the directed wall counts
transports every angular constraint of the original word. -/
theorem angular_relabel {n m N : ℕ} (C D : Fin n → Fin n → ℕ)
    (e : Fin n → Fin n) (a : Fin n) (rev : Bool)
    (hinj : Function.Injective e)
    (hw : wordWinding e a rev)
    (hc : ∀ i j, D i j = if rev then C (e j) (e i) else C (e i) (e j))
    (x t : Fin n → ℝ) (h : Angular N m C x t) :
    Angular N m D (fun i => x (e i)) (wordAngles t e a rev) := by
  constructor
  · intro i
    exact h.nonneg (e i)
  · intro i
    exact h.cap (e i)
  · intro i j hij
    have hne : e i ≠ e j := fun he => hij (hinj he)
    rw [wordAngles_arc t e a rev hw i j]
    cases rev
    · exact h.gap _ _ hne
    · exact h.gap _ _ (Ne.symm hne)
  · intro i j hij
    have hne : e i ≠ e j := fun he => hij (hinj he)
    rw [wordAngles_arc t e a rev hw i j]
    cases rev
    · exact h.pair _ _ hne
    · simp only [if_true]
      rw [sqDist_symm]
      exact h.pair _ _ (Ne.symm hne)
  · intro i j hij hD
    have hne : e i ≠ e j := fun he => hij (hinj he)
    rw [wordAngles_arc t e a rev hw i j,hc i j]
    cases rev
    · exact h.chain _ _ hne (by simpa [hc i j] using hD)
    · simp only [if_true]
      obtain ⟨ch⟩ := h.chain _ _ (Ne.symm hne) (by simpa [hc i j] using hD)
      exact ⟨reverseChain ch⟩
  · intro i
    exact h.full (e i)
  · exact h.outer

/-- The original exclusion result transports back to the
uncanonicalized physical word under the certified relabeling. -/
theorem physical_exclusion_relabel {n : ℕ} (c d : List ℕ)
    (e : Fin n → Fin n) (a : Fin n) (rev : Bool)
    (hinj : Function.Injective e) (hw : wordWinding e a rev)
    (hm : c.sum = d.sum)
    (hc : ∀ i j : Fin n, cyclicCount d i.val j.val =
      if rev then cyclicCount c (e j).val (e i).val
      else cyclicCount c (e i).val (e j).val)
    (hd : PhysicalExclusion n d) : PhysicalExclusion n c := by
  intro r hr hp
  obtain ⟨t,ht⟩ := hp
  apply hd (fun i => r (e i)) (fun i => hr (e i))
  change WordFeasible 1 d (gridPoint 1 (fun i => r (e i)))
  unfold WordFeasible
  rw [← hm]
  exact ⟨wordAngles t e a rev,
    angular_relabel _ _ e a rev hinj hw hc _ t ht⟩


/-- Original rotation of the word, or rotation after reversal.
The reflection of core indices differs from the reflection of gap
indices by one, since a gap follows its initial core. -/
def dihedralCore {n : ℕ} (s : Fin n) (rev : Bool) (i : Fin n) : Fin n :=
  ⟨(if rev then 2*n-s.val-i.val else s.val+i.val)%n,
    Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

def dihedralGap {n : ℕ} (s : Fin n) (rev : Bool) (j : ℕ) : ℕ :=
  (if rev then 2*n-1-s.val-j else s.val+j)%n

def arcIndices (n i j : ℕ) : List ℕ :=
  (List.range ((j+n-i)%n)).map (fun t => (i+t)%n)

/-- This is only a finite identity on indices (at most 13 indices),
not an enumeration of geometric configurations or a search.
It is independent of all values of the gap word. -/
def dihedralIndexOK (n : ℕ) : Prop :=
  ∀ (a s : Fin n) (rev : Bool), a.val = 0 →
    Function.Injective (dihedralCore s rev) ∧
    wordWinding (dihedralCore s rev) a rev ∧
    ∀ i j : Fin n,
      (arcIndices n i.val j.val).map (dihedralGap s rev) =
        if rev then (arcIndices n (dihedralCore s rev j).val
          (dihedralCore s rev i).val).reverse
        else arcIndices n (dihedralCore s rev i).val (dihedralCore s rev j).val

instance (n : ℕ) : Decidable (dihedralIndexOK n) := by
  unfold dihedralIndexOK Function.Injective wordWinding
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dihedralIndex_checked (n : ℕ) (hn : 8 ≤ n ∧ n ≤ 13) :
    dihedralIndexOK n := by
  obtain ⟨hlo,hhi⟩ := hn
  interval_cases n <;> decide

/-- The checked index identity lifts to actual symbolic gap counts
for arbitrary word entries. There is no arithmetic enumeration of
compositions in this proof. -/
theorem cyclicCount_relabel {n : ℕ} (s : Fin n) (rev : Bool)
    (c d : List ℕ) (hc : c.length = n) (hd : d.length = n)
    (hentries : ∀ k < n, d.getD k 0 = c.getD (dihedralGap s rev k) 0)
    (hindex : ∀ i j : Fin n,
      (arcIndices n i.val j.val).map (dihedralGap s rev) =
        if rev then (arcIndices n (dihedralCore s rev j).val
          (dihedralCore s rev i).val).reverse
        else arcIndices n (dihedralCore s rev i).val (dihedralCore s rev j).val)
    (i j : Fin n) :
    cyclicCount d i.val j.val =
      if rev then cyclicCount c (dihedralCore s rev j).val (dihedralCore s rev i).val
      else cyclicCount c (dihedralCore s rev i).val (dihedralCore s rev j).val := by
  have hmem (k : ℕ) (hk : k ∈ arcIndices n i.val j.val) : k < n := by
    unfold arcIndices at hk
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hk
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)
  have he : (arcIndices n i.val j.val).map (fun k => d.getD k 0) =
      (arcIndices n i.val j.val).map (fun k => c.getD (dihedralGap s rev k) 0) := by
    apply List.map_congr_left
    intro k hk
    exact hentries k (hmem k hk)
  have hi := congrArg (fun l : List ℕ => (l.map (fun k => c.getD k 0)).sum)
    (hindex i j)
  simp only [List.map_map,Function.comp_def] at hi
  unfold cyclicCount
  simp only [hc,hd]
  simp only [arcIndices,List.map_map,Function.comp_def] at he
  rw [he]
  cases rev
  · simpa [arcIndices,List.map_map,Function.comp_def] using hi
  · simpa [arcIndices,List.map_map,Function.comp_def,List.map_reverse,List.sum_reverse] using hi


/-- Reflection of the gap index in a word followed by a rotation. -/
theorem reflectedGap_index {n : ℕ} (s : Fin n) (k : ℕ) (hk : k < n) :
    dihedralGap s true k = n-1-(k+s.val)%n := by
  have hs := s.isLt
  have hn : 0 < n := by omega
  unfold dihedralGap
  simp only [if_true]
  by_cases h : k+s.val < n
  · rw [Nat.mod_eq_of_lt h]
    have he : 2*n-1-s.val-k = (n-1-(k+s.val))+n := by omega
    rw [he]
    simp [Nat.add_mod,Nat.mod_eq_of_lt (show n-1-(k+s.val) < n by omega)]
  · have hle : n ≤ k+s.val := by omega
    have he : k+s.val = (k+s.val-n)+n := by omega
    have hmod : (k+s.val)%n = k+s.val-n := by
      conv_lhs => rw [he]
      simp [Nat.add_mod,Nat.mod_eq_of_lt (show k+s.val-n < n by omega)]
    rw [hmod,Nat.mod_eq_of_lt (show 2*n-1-s.val-k < n by omega)]
    omega

/-- The numerical gap map agrees with Python's literal
`rotateWord` of the original or reversed list. -/
theorem dihedral_entries {n : ℕ} (s : Fin n) (rev : Bool)
    (c : List ℕ) (hc : c.length = n)
    (k : ℕ) (hk : k < n) :
    ((if rev then c.reverse else c).rotate s.val).getD k 0 =
      c.getD (dihedralGap s rev k) 0 := by
  have hs := s.isLt
  have hn : 0 < n := by omega
  cases rev
  · change (c.rotate s.val).getD k 0 = _
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_rotate (by omega : k < c.length)]
    simp [dihedralGap,hc,Nat.add_comm]
  · change (c.reverse.rotate s.val).getD k 0 = _
    rw [reflectedGap_index s k hk]
    simp only [List.getD_eq_getElem?_getD]
    have hlen : c.reverse.length = n := by simp [hc]
    rw [List.getElem?_rotate (by omega : k < c.reverse.length)]
    rw [hlen]
    have hmod : (k+s.val)%n < n := Nat.mod_lt _ hn
    have hrev : (k+s.val)%n < c.reverse.length := by omega
    have hidx : n-1-(k+s.val)%n < c.length := by omega
    rw [List.getElem?_eq_getElem hrev,List.getElem?_eq_getElem hidx]
    simp [List.getElem_reverse,hc]

/-- Every original canonical orbit representative comes with a
specific core permutation and exact directed-count transport. -/
theorem orbit_relabel_data {n : ℕ} (hn : 8 ≤ n ∧ n ≤ 13)
    (c d : List ℕ) (hc : c.length = n)
    (horbit : d ∈ Composition.orbitWords c) :
    c.sum = d.sum ∧
      ∃ e : Fin n → Fin n, ∃ a : Fin n, ∃ rev : Bool,
        Function.Injective e ∧ wordWinding e a rev ∧
        ∀ i j : Fin n, cyclicCount d i.val j.val =
          if rev then cyclicCount c (e j).val (e i).val
          else cyclicCount c (e i).val (e j).val := by
  have hp : 0 < c.length := by omega
  have hperm := Composition.orbit_perm hp horbit
  have hd : d.length = n := hperm.length_eq.trans hc
  have hm : c.sum = d.sum := hperm.sum_eq.symm
  have he : ∃ s : Fin n, ∃ rev : Bool,
      d = (if rev then c.reverse else c).rotate s.val := by
    rcases (Composition.mem_orbitWords hp).mp horbit with h | h
    · obtain ⟨j,hj⟩ := h
      let s : Fin n := ⟨j%n,Nat.mod_lt _ (by omega)⟩
      refine ⟨s,false,?_⟩
      change d = c.rotate (j%n)
      rw [← hc,List.rotate_mod,hj]
    · obtain ⟨j,hj⟩ := h
      let s : Fin n := ⟨j%n,Nat.mod_lt _ (by omega)⟩
      refine ⟨s,true,?_⟩
      change d = c.reverse.rotate (j%n)
      have hlen : c.reverse.length = n := by simp [hc]
      rw [← hlen,List.rotate_mod,hj]
  obtain ⟨s,rev,he⟩ := he
  let a : Fin n := ⟨0,by omega⟩
  obtain ⟨hinj,hw,hindex⟩ := dihedralIndex_checked n hn a s rev rfl
  refine ⟨hm,dihedralCore s rev,a,rev,hinj,hw,?_⟩
  intro i j
  apply cyclicCount_relabel s rev c d hc hd _ hindex
  intro k hk
  rw [he]
  exact dihedral_entries s rev c hc k hk

/-- Transport a feasible word, not only its exclusion. In particular
this preserves all the data needed by the seven remaining classes. -/
theorem orbit_feasible_transport {n : ℕ} (hn : 8 ≤ n ∧ n ≤ 13)
    (c d : List ℕ) (hc : c.length = n)
    (horbit : d ∈ Composition.orbitWords c)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ q)
    (hp : PhysicalWordFeasible c r) :
    ∃ e : Fin n → Fin n,
      Function.Injective e ∧
      (∀ i, 0 ≤ r (e i) ∧ r (e i) ≤ q) ∧
      PhysicalWordFeasible d (fun i => r (e i)) := by
  obtain ⟨hm,e,a,rev,hinj,hw,hcount⟩ := orbit_relabel_data hn c d hc horbit
  obtain ⟨t,ht⟩ := hp
  refine ⟨e,hinj,fun i => hr (e i),?_⟩
  change WordFeasible 1 d (gridPoint 1 (fun i => r (e i)))
  unfold WordFeasible
  rw [← hm]
  exact ⟨wordAngles t e a rev,
    angular_relabel _ _ e a rev hinj hw hcount _ t ht⟩

theorem orbit_exclusion_transport {n : ℕ} (hn : 8 ≤ n ∧ n ≤ 13)
    (c d : List ℕ) (hc : c.length = n)
    (horbit : d ∈ Composition.orbitWords c)
    (hex : PhysicalExclusion n d) : PhysicalExclusion n c := by
  intro r hr hp
  obtain ⟨e,_,he,hp'⟩ := orbit_feasible_transport hn c d hc horbit r hr hp
  exact hex _ he hp'

/-- The canonicalization used in the original Python archive is
existence-preserving for the necessary geometric interface. -/
theorem canonical_feasible {n m : ℕ} (hn : 8 ≤ n ∧ n ≤ 13)
    (c : List ℕ) (hc : c ∈ Composition.words n m)
    (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ q)
    (hp : PhysicalWordFeasible c r) :
    ∃ d ∈ Composition.canonicalWords n m, ∃ u : Fin n → ℝ,
      (∀ i, 0 ≤ u i ∧ u i ≤ q) ∧ PhysicalWordFeasible d u := by
  obtain ⟨d,hd,horbit⟩ := Composition.canonicalWords_complete (by omega : 0 < n) hc
  obtain ⟨e,_,he,hp'⟩ := orbit_feasible_transport hn c d
    (Composition.mem_words.mp hc).1 horbit r hr hp
  exact ⟨d,hd,fun i => r (e i),he,hp'⟩

#print axioms orbit_relabel_data
#print axioms orbit_feasible_transport
#print axioms canonical_feasible

#print axioms orbit_exclusion_transport

#print axioms dihedralIndex_checked
#print axioms cyclicCount_relabel

#print axioms wordAngles_arc
#print axioms angular_relabel
#print axioms physical_exclusion_relabel

/-- Delete the fixed origin and relabel the retained core angles exactly
as in the archived canonicalization. The resulting fine-grid point
satisfies the seven-core geometric interface of the radial certificate. -/
theorem projected_feasible (p : Params 8) (roots : List (Box 7))
    (b : Box 8) (l : Link roots) (x : Fin 8 → ℝ)
    (h : linkOK p roots b l) (hp : Feasible 1024 p x) :
    Polar.Feasible (projectedPoint x l.core) := by
  obtain ⟨_,_,_,hinj,hcounts,hwind,_⟩ := h
  obtain ⟨t,hg⟩ := hp
  refine ⟨?_,relabelAngles t l.core l.reversed,?_⟩
  · intro i
    constructor
    · exact mul_nonneg (by norm_num [scaleFactor]) (hg.nonneg (l.core i))
    · rw [projected_radius]
      exact hg.cap (l.core i)
  · intro i j hij
    have hne : l.core i ≠ l.core j := fun he => hij (hinj i j he)
    have hc := hcounts i j
    have hpos : 0 < Table.arcCount i j := by
      fin_cases i <;> fin_cases j <;> first | contradiction | decide
    have ha := relabel_arc t l.core l.reversed hwind i j
    rw [ha,projected_radius,projected_radius]
    by_cases hrev : l.reversed = true
    · simp [hrev] at hc ⊢
      have hn : p.C (l.core j) (l.core i) ≠ 0 := by omega
      have hs : Polar.nSteps i j = p.C (l.core j) (l.core i)-1 := by
        unfold Polar.nSteps
        omega
      refine ⟨(hg.gap _ _ (Ne.symm hne)).1,?_,?_⟩
      · rw [sqDist_symm]
        exact hg.pair _ _ (Ne.symm hne)
      · rw [hs]
        obtain ⟨ch⟩ := hg.chain _ _ (Ne.symm hne) hn
        exact ⟨reverseChain ch⟩
    · have hfalse : l.reversed = false := by cases h' : l.reversed <;> simp_all
      simp [hfalse] at hc ⊢
      have hn : p.C (l.core i) (l.core j) ≠ 0 := by omega
      have hs : Polar.nSteps i j = p.C (l.core i) (l.core j)-1 := by
        unfold Polar.nSteps
        omega
      refine ⟨(hg.gap _ _ hne).1,hg.pair _ _ hne,?_⟩
      rw [hs]
      exact hg.chain _ _ hne hn

#print axioms relabel_arc
#print axioms projected_feasible

#print axioms projected_radius
#print axioms link_sound
#print axioms links_sound

end TerminalTransfer

#print axioms centers_packing
#print axioms prefix_radius
#print axioms prefix_moment
#print axioms origin
#print axioms necessary

end CirclePacking21.NecessaryGeometry
