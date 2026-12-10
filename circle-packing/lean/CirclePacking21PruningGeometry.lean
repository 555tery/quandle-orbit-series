import CirclePacking21WallMinimum
import CirclePacking21OriginalPruning

/-! Instantiate the entire angular field of ReplayRules.Necessary
using the archived coarse or fine table. All geometric angles are
unscaled until this bridge. No numerical closure result is assumed. -/
namespace CirclePacking21.PruningGeometry

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.ReplayRules
open scoped BigOperators
set_option maxHeartbeats 0

local notation "B" => (CirclePacking21.Table.B : ℝ)
local notation "S" => (100000000:ℝ)

noncomputable def rarc {n : ℕ} (t : Fin n → ℝ) (i j : Fin n) : ℝ :=
  t j-t i+(if j < i then 2*Real.pi else 0)

/-- Physical angular data of a cyclic class. Its witnesses can be
constructed by unrolling a sorted polar configuration. The full
wall chain starts and ends at the same core, after one revolution. -/
structure Angular {n : ℕ} (N m : ℕ) (C : Fin n → Fin n → ℕ)
    (x : Fin n → ℝ) (t : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ x i
  cap : ∀ i, (CoarseTable.rad N (x i))^2 ≤ B^2-4
  gap : ∀ i j, i ≠ j → 0 ≤ rarc t i j ∧ rarc t i j ≤ 2*Real.pi
  pair : ∀ i j, i ≠ j → 4 ≤ sqDist (CoarseTable.rad N (x i))
    (CoarseTable.rad N (x j)) (Real.cos (rarc t i j))
  chain : ∀ i j, i ≠ j → C i j ≠ 0 → Nonempty
    (Polar.WallChain (CoarseTable.rad N (x i)) (CoarseTable.rad N (x j))
      (rarc t i j) (C i j-1))
  full : ∀ i, Nonempty (Polar.WallChain (CoarseTable.rad N (x i))
    (CoarseTable.rad N (x i)) (2*Real.pi) (m-1))
  outer : ∃ g : Fin m → ℝ,
    (∀ i, 0 ≤ g i ∧ 4 ≤ sqDist B B (Real.cos (g i))) ∧
    (∑ i, g i) ≤ 2*Real.pi

theorem rad_nonneg {n : ℕ} {N m : ℕ} {C : Fin n → Fin n → ℕ}
    {x t : Fin n → ℝ} (h : Angular N m C x t) (i : Fin n) :
    0 ≤ CoarseTable.rad N (x i) :=
  mul_nonneg (CoarseTable.step_nonneg N) (h.nonneg i)

theorem scaled_arc {n : ℕ} (t : Fin n → ℝ) (i j : Fin n) :
    arc (fun k => S*t k) (S*(2*Real.pi)) i j = S*rarc t i j := by
  by_cases h : j < i <;> simp [arc,rarc,h] <;> ring

theorem alpha_cert :
    CirclePacking21.Table.validAngle CirclePacking21.Table.B CirclePacking21.Table.B
      (CoarseTable.angle 47477845) := by
  norm_num [CirclePacking21.Table.validAngle,CirclePacking21.Table.B,
    CoarseTable.angle,CirclePacking21.Cosine.poly38]

theorem tau_cert : S*(2*Real.pi) ≤ (628318531:ℝ) := by
  linarith [Real.pi_lt_d20]

theorem outer_bound {n : ℕ} {N m : ℕ} {C : Fin n → Fin n → ℕ}
    {x t : Fin n → ℝ} (h : Angular N m C x t) (a : ℤ)
    (ha : CirclePacking21.Table.validAngle CirclePacking21.Table.B CirclePacking21.Table.B
      (CoarseTable.angle a)) :
    (m:ℝ)*(a:ℝ) ≤ S*(2*Real.pi) := by
  obtain ⟨g,hg,hs⟩ := h.outer
  have hsum : (∑ _ : Fin m, (CoarseTable.angle a:ℝ)) ≤ ∑ i, g i :=
    Finset.sum_le_sum (fun i _ => CirclePacking21.Table.validAngle_sound
      _ _ _ _ ha (hg i).1 (hg i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [CoarseTable.ang_cast] at hsum
  linarith

/-- The angular payload of Necessary, for any original table parameters
whose entries and alpha/tau are certified. The same t and v witnesses
work simultaneously for every box containing x. -/
theorem angles {n : ℕ} (N : ℕ) (p : Params n)
    (h : CirclePacking21.Table.HTable) (d : CirclePacking21.Table.DTable)
    (hh : ∀ e ∈ h, CoarseTable.wallOK N e)
    (hd : ∀ e ∈ d, CoarseTable.pairOK N e)
    (hH : p.H = CoarseTable.H h) (hD : p.D = CoarseTable.D d)
    (ha : CirclePacking21.Table.validAngle CirclePacking21.Table.B CirclePacking21.Table.B
      (CoarseTable.angle p.alpha))
    (hT : S*(2*Real.pi) ≤ (p.tau:ℝ))
    (x t : Fin n → ℝ) (hg : Angular N p.m p.C x t) :
    ∃ u v : Fin n → ℝ, ∃ T : ℝ,
      T ≤ (p.tau:ℝ) ∧ (p.m:ℝ)*(p.alpha:ℝ) ≤ T ∧
      (∀ i, 2*v i+((p.m-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ T) ∧
      (∀ i j, i ≠ j → p.C i j ≠ 0 →
        v i+v j+((p.C i j-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ arc u T i j) ∧
      (∀ b, InBox b x →
        Respects (weights p b) u ∧
        (∀ i, (p.H (b.lo i):ℝ) ≤ v i) ∧
        (∀ i j, i ≠ j →
          (pairLower p b i j:ℝ) ≤ arc u T i j ∧
          (pairLower p b i j:ℝ) ≤ T-arc u T i j)) := by
  let u : Fin n → ℝ := fun k => S*t k
  let v : Fin n → ℝ := fun k => S*WallMinimum.v (CoarseTable.rad N (x k))
  let T : ℝ := S*(2*Real.pi)
  have hc (i j : Fin n) (hne : i ≠ j) (hn : p.C i j ≠ 0) :
      v i+v j+((p.C i j-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ arc u T i j := by
    obtain ⟨ch⟩ := hg.chain i j hne hn
    have hp := WallMinimum.chain_min _ _ _ (p.C i j) p.alpha
      (rad_nonneg hg i) (rad_nonneg hg j) ha ch
    change _ ≤ arc (fun k => S*t k) (S*(2*Real.pi)) i j
    rw [scaled_arc]
    dsimp [v]
    linarith
  refine ⟨u,v,T,hT,outer_bound hg _ ha,?_,hc,?_⟩
  · intro i
    obtain ⟨ch⟩ := hg.full i
    exact WallMinimum.full_turn _ _ _ (rad_nonneg hg i) ha ch
  · intro b hx
    have hv (i : Fin n) : (p.H (b.lo i):ℝ) ≤ v i := by
      rw [hH]
      exact WallMinimum.table_le N h hh b x hx hg.nonneg i (hg.cap i)
    have hp (i j : Fin n) (hne : i ≠ j) :
        (pairLower p b i j:ℝ) ≤ arc u T i j ∧
        (pairLower p b i j:ℝ) ≤ T-arc u T i j := by
      have he : Real.cos (2*Real.pi-rarc t i j) = Real.cos (rarc t i j) := by
        rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
        ring
      have h1 := CoarseTable.pair_bound N d hd b x hx hg.nonneg i j _
        (hg.gap i j hne).1 (hg.pair i j hne)
      have h2 := CoarseTable.pair_bound N d hd b x hx hg.nonneg i j _
        (sub_nonneg.mpr (hg.gap i j hne).2) (by rw [he]; exact hg.pair i j hne)
      rw [CoarseTable.ang_cast] at h1 h2
      unfold pairLower
      rw [hD]
      change (CoarseTable.pairLower d b i j:ℝ) ≤ arc u T i j ∧
        (CoarseTable.pairLower d b i j:ℝ) ≤ T-arc u T i j
      have harc : arc u T i j = S*rarc t i j := scaled_arc t i j
      rw [harc]
      change _ ≤ _ ∧ _ ≤ S*(2*Real.pi)-_
      constructor <;> linarith
    refine ⟨?_,hv,hp⟩
    intro i j
    by_cases he : i = j
    · subst j
      simp [weights]
    · unfold weights
      rw [if_neg he]
      apply arcWeight_sound (pairLower p b i j) (p.H (b.lo i)) (p.H (b.lo j))
        p.alpha p.tau (p.C i j) (decide (j < i)) (u i) (u j) T hT
      · have h := (hp i j he).1
        by_cases hw : j < i <;> simpa [arc,hw] using h
      · intro hn
        have h := hc i j he hn
        have h' := hv i
        have h'' := hv j
        by_cases hw : j < i <;> simp [arc,hw] at h ⊢ <;> linarith

theorem angles_of_valid {n : ℕ} (N : ℕ) (p : Params n)
    (hh : ∀ i, CirclePacking21.Table.validAngle (CoarseTable.radius N (max 0 i))
      CirclePacking21.Table.B (CoarseTable.angle (p.H i)))
    (hd : ∀ i j, CirclePacking21.Table.validAngle (CoarseTable.radius N (max 0 i))
      (CoarseTable.radius N (max 0 j)) (CoarseTable.angle (p.D i j)))
    (ha : CirclePacking21.Table.validAngle CirclePacking21.Table.B CirclePacking21.Table.B
      (CoarseTable.angle p.alpha))
    (hT : S*(2*Real.pi) ≤ (p.tau:ℝ))
    (x t : Fin n → ℝ) (hg : Angular N p.m p.C x t) :
    ∃ u v : Fin n → ℝ, ∃ T : ℝ,
      T ≤ (p.tau:ℝ) ∧ (p.m:ℝ)*(p.alpha:ℝ) ≤ T ∧
      (∀ i, 2*v i+((p.m-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ T) ∧
      (∀ i j, i ≠ j → p.C i j ≠ 0 →
        v i+v j+((p.C i j-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ arc u T i j) ∧
      (∀ b, InBox b x →
        Respects (weights p b) u ∧
        (∀ i, (p.H (b.lo i):ℝ) ≤ v i) ∧
        (∀ i j, i ≠ j →
          (pairLower p b i j:ℝ) ≤ arc u T i j ∧
          (pairLower p b i j:ℝ) ≤ T-arc u T i j)) := by
  let u : Fin n → ℝ := fun k => S*t k
  let v : Fin n → ℝ := fun k => S*WallMinimum.v (CoarseTable.rad N (x k))
  let T : ℝ := S*(2*Real.pi)
  have hc (i j : Fin n) (hne : i ≠ j) (hn : p.C i j ≠ 0) :
      v i+v j+((p.C i j-1:ℕ):ℝ)*(p.alpha:ℝ) ≤ arc u T i j := by
    obtain ⟨ch⟩ := hg.chain i j hne hn
    have hp := WallMinimum.chain_min _ _ _ (p.C i j) p.alpha
      (rad_nonneg hg i) (rad_nonneg hg j) ha ch
    change _ ≤ arc (fun k => S*t k) (S*(2*Real.pi)) i j
    rw [scaled_arc]
    dsimp [v]
    linarith
  refine ⟨u,v,T,hT,outer_bound hg _ ha,?_,hc,?_⟩
  · intro i
    obtain ⟨ch⟩ := hg.full i
    exact WallMinimum.full_turn _ _ _ (rad_nonneg hg i) ha ch
  · intro b hx
    have hv (i : Fin n) : (p.H (b.lo i):ℝ) ≤ v i := by
      exact WallMinimum.table_le_of_valid N p.H hh b x hx hg.nonneg i (hg.cap i)
    have hp (i j : Fin n) (hne : i ≠ j) :
        (pairLower p b i j:ℝ) ≤ arc u T i j ∧
        (pairLower p b i j:ℝ) ≤ T-arc u T i j := by
      have he : Real.cos (2*Real.pi-rarc t i j) = Real.cos (rarc t i j) := by
        rw [Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi]
        ring
      have h1 := CoarseTable.pair_bound_of_valid N p.D hd b x hx hg.nonneg i j _
        (hg.gap i j hne).1 (hg.pair i j hne)
      have h2 := CoarseTable.pair_bound_of_valid N p.D hd b x hx hg.nonneg i j _
        (sub_nonneg.mpr (hg.gap i j hne).2) (by rw [he]; exact hg.pair i j hne)
      rw [CoarseTable.ang_cast] at h1 h2
      unfold pairLower
      change (CoarseTable.pairLowerFn p.D b i j:ℝ) ≤ arc u T i j ∧
        (CoarseTable.pairLowerFn p.D b i j:ℝ) ≤ T-arc u T i j
      have harc : arc u T i j = S*rarc t i j := scaled_arc t i j
      rw [harc]
      change _ ≤ _ ∧ _ ≤ S*(2*Real.pi)-_
      constructor <;> linarith
    refine ⟨?_,hv,hp⟩
    intro i j
    by_cases he : i = j
    · subst j
      simp [weights]
    · unfold weights
      rw [if_neg he]
      apply arcWeight_sound (pairLower p b i j) (p.H (b.lo i)) (p.H (b.lo j))
        p.alpha p.tau (p.C i j) (decide (j < i)) (u i) (u j) T hT
      · have h := (hp i j he).1
        by_cases hw : j < i <;> simpa [arc,hw] using h
      · intro hn
        have h := hc i j he hn
        have h' := hv i
        have h'' := hv j
        by_cases hw : j < i <;> simp [arc,hw] at h ⊢ <;> linarith

/-- Safe strict lower sum bound at the original integer scale. -/
theorem triangle {n : ℕ} {N m : ℕ} {C : Fin n → Fin n → ℕ}
    {x t : Fin n → ℝ} (hg : Angular N m C x t) (p : ℤ)
    (hround : ((p-1:ℤ):ℝ)*((CirclePacking21.Table.q:ℝ)/N) < 2)
    (i j : Fin n) (hne : i ≠ j) :
    ((p-1:ℤ):ℝ) < x i+x j := by
  have h := Profile.pair_radius_sum _ _ _ (rad_nonneg hg i) (rad_nonneg hg j)
    (hg.pair i j hne)
  unfold CoarseTable.rad at h
  by_contra! hb
  have hprod := mul_le_mul_of_nonneg_left hb (CoarseTable.step_nonneg N)
  linarith

#print axioms alpha_cert
#print axioms tau_cert
#print axioms angles
#print axioms triangle

end CirclePacking21.PruningGeometry
