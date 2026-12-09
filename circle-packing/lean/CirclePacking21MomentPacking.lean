import CirclePacking21Moment
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Complete the geometric moment inequality for disjoint open unit disks.
Boundary intersections do not matter: IsPacking already supplies disjoint
open disks. Symmetry cancels the cross term without a coordinate integral. -/
namespace CirclePacking21.MomentPacking

open MeasureTheory Set Metric CirclePacking21.Moment
open scoped BigOperators ENNReal
set_option maxHeartbeats 0

theorem integrable_ball (f : E → ℝ) (hf : Continuous f) (p : E) (r : ℝ) :
    IntegrableOn f (ball p r) := by
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall

theorem translated_area (p : E) (r : ℝ) (hr : 0 ≤ r) :
    volume.real (ball p r) = Real.pi*r^2 := by
  rw [Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

theorem translate_integral (p : E) (f : E → ℝ) :
    (∫ x in ball p 1, f x) = ∫ x in ball (0:E) 1, f (p+x) := by
  let g := (ball p 1).indicator f
  have h := integral_add_left_eq_self (μ := (volume : Measure E)) g p
  have he : (fun x => g (p+x)) =
      (ball (0:E) 1).indicator (fun x => f (p+x)) := by
    funext x
    have hm : p+x ∈ ball p 1 ↔ x ∈ ball (0:E) 1 := by
      simp [Metric.mem_ball,dist_eq_norm]
    by_cases hx : x ∈ ball (0:E) 1
    · simp [g,hx,hm.mpr hx]
    · have hh : p+x ∉ ball p 1 := fun h => hx (hm.mp h)
      simp [g,hx,hh]
  rw [he,integral_indicator measurableSet_ball] at h
  unfold g at h
  rw [integral_indicator measurableSet_ball] at h
  exact h.symm

theorem symmetry_integral (f : E → ℝ) :
    (∫ x in ball (0:E) 1, f (-x)) = ∫ x in ball (0:E) 1, f x := by
  let g := (ball (0:E) 1).indicator f
  have h := integral_neg_eq_self g (volume : Measure E)
  have he : (fun x => g (-x)) =
      (ball (0:E) 1).indicator (fun x => f (-x)) := by
    funext x
    by_cases hx : ‖x‖ < 1 <;> simp [g,Metric.mem_ball,dist_zero_right,hx]
  rw [he,integral_indicator measurableSet_ball] at h
  unfold g at h
  rwa [integral_indicator measurableSet_ball] at h

theorem translated_moment (p : E) :
    (∫ x in ball p 1, ‖x‖^2) = Real.pi*(‖p‖^2+1/2) := by
  rw [translate_integral]
  let f : E → ℝ := fun x => ‖p+x‖^2
  have hf : Continuous f := by fun_prop
  have hg : Continuous (fun x : E => f (-x)) := hf.comp continuous_neg
  have hI := integrable_ball f hf 0 1
  have hJ := integrable_ball (fun x => f (-x)) hg 0 1
  have hs := symmetry_integral f
  have he := integral_add hI hJ
  have hpoint : (fun x : E => f x+f (-x)) =
      fun x => 2*‖p‖^2+2*‖x‖^2 := by
    funext x
    dsimp [f]
    have h := parallelogram_law_with_norm ℝ p x
    rw [sub_eq_add_neg] at h
    linarith only [h]
  rw [hpoint] at he
  have hc : IntegrableOn (fun _ : E => (2*‖p‖^2)) (ball 0 1) :=
    integrable_ball _ continuous_const 0 1
  have hd : IntegrableOn (fun x : E => 2*‖x‖^2) (ball 0 1) :=
    integrable_ball _ (by fun_prop) 0 1
  rw [integral_add hc hd,setIntegral_const,smul_eq_mul,integral_const_mul,
    ball_area 1 (by norm_num),centered_moment 1 (by norm_num),hs] at he
  change (∫ x in ball (0:E) 1, f x) = _
  norm_num at he
  linarith

/-- The original moment cutoff holds for every finite set of centers,
without assuming a container radius or a particular angular order. -/
theorem packing_moment {n : ℕ} (c : Fin n → E)
    (hsep : ∀ i j, i ≠ j → Disjoint (ball (c i) 1) (ball (c j) 1)) :
    (n:ℝ)*((n:ℝ)-1)/2 ≤ ∑ i, ‖c i‖^2 := by
  let S : Fin n → Set E := fun i => ball (c i) 1
  let A : Set E := ⋃ i ∈ (Finset.univ : Finset (Fin n)), S i
  let R := Real.sqrt (n:ℝ)
  let B := ball (0:E) R
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hmeas : ∀ i : Fin n, MeasurableSet (S i) := fun _ => measurableSet_ball
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) S := by
    intro i _ j _ hij
    exact hsep i j hij
  have hA : MeasurableSet A := by
    unfold A
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hmeas i))
  have hB : MeasurableSet B := measurableSet_ball
  have hfin : ∀ i : Fin n, volume (S i) ≠ ∞ := fun _ => measure_ball_lt_top.ne
  have harea : volume.real A = Real.pi*(n:ℝ) := by
    unfold A
    rw [measureReal_biUnion_finset hd (fun i _ => hmeas i) (fun i _ => hfin i)]
    simp only [S,translated_area _ 1 (by norm_num),one_pow,mul_one,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hareaB : volume.real B = Real.pi*(n:ℝ) := by
    unfold B
    rw [ball_area R hR,hR2]
  have hμA : volume A ≠ ∞ := by
    unfold A
    have h := measure_biUnion_finset (μ := (volume : Measure E)) hd (fun i _ => hmeas i)
    rw [h]
    exact ENNReal.sum_ne_top.mpr (fun i _ => hfin i)
  have hμB : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hcont : Continuous (fun x : E => ‖x‖^2) := by fun_prop
  have hIA : IntegrableOn (fun x : E => ‖x‖^2) A := by
    unfold A
    rw [integrableOn_finset_iUnion]
    exact fun i _ => integrable_ball _ hcont (c i) 1
  have hIB : IntegrableOn (fun x : E => ‖x‖^2) B :=
    integrable_ball _ hcont 0 R
  have hcomp := rearrange volume (fun x : E => ‖x‖^2) A B (R^2)
    hA hB hμA hμB (harea.trans hareaB.symm) hIA hIB
    (by
      intro x hx
      have h : ‖x‖ < R := by simpa [B,Metric.mem_ball] using hx
      exact (sq_le_sq₀ (norm_nonneg _) hR).mpr h.le)
    (by
      intro x hx
      have h : R ≤ ‖x‖ := by simpa [B,Metric.mem_ball,not_lt] using hx
      exact (sq_le_sq₀ hR (norm_nonneg _)).mpr h)
  apply moment_of_integrals n (fun i => ‖c i‖) _ _ _ _ hcomp
  · unfold A
    rw [integral_biUnion_finset _ (fun i _ => hmeas i) hd
      (fun i _ => integrable_ball _ hcont (c i) 1)]
    apply Finset.sum_congr rfl
    intro i _
    exact translated_moment (c i)
  · unfold B
    rw [centered_moment R hR,show R^4 = (R^2)^2 by ring,hR2]

#print axioms translated_moment
#print axioms packing_moment

end CirclePacking21.MomentPacking
