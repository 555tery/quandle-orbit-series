import CirclePacking21CoarseTable
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The original moment cut: rearrangement of equal-area sets, radial
moment of a centered disk, and the exact ceiling thresholds. No new
geometric pruning rule is introduced. -/
namespace CirclePacking21.Moment

open MeasureTheory Set Metric
open scoped BigOperators ENNReal
set_option maxHeartbeats 0

/-- Equal-mass rearrangement: transfer the part outside a sublevel
set to the missing part inside it. The proof uses only integral
monotonicity and additivity, not a rearrangement theorem as an axiom. -/
theorem rearrange {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (A B : Set X) (c : ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hμA : μ A ≠ ∞) (hμB : μ B ≠ ∞)
    (hmass : μ.real A = μ.real B)
    (hfA : IntegrableOn f A μ) (hfB : IntegrableOn f B μ)
    (hin : ∀ x ∈ B, f x ≤ c)
    (hout : ∀ x ∉ B, c ≤ f x) :
    (∫ x in B, f x ∂μ) ≤ ∫ x in A, f x ∂μ := by
  have hAB := integral_inter_add_sdiff hB hfA
  have hBA := integral_inter_add_sdiff hA hfB
  rw [Set.inter_comm B A] at hBA
  have hconstA : IntegrableOn (fun _ : X => (1:ℝ)) A μ :=
    integrableOn_const hμA
  have hconstB : IntegrableOn (fun _ : X => (1:ℝ)) B μ :=
    integrableOn_const hμB
  have hma := integral_inter_add_sdiff hB hconstA
  have hmb := integral_inter_add_sdiff hA hconstB
  rw [Set.inter_comm B A] at hmb
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hma hmb
  have hdiff : μ.real (A \ B) = μ.real (B \ A) := by linarith
  have hμad : μ (A \ B) ≠ ∞ := ne_top_of_le_ne_top hμA (measure_mono sdiff_subset)
  have hμbd : μ (B \ A) ≠ ∞ := ne_top_of_le_ne_top hμB (measure_mono sdiff_subset)
  have hlow := setIntegral_ge_of_const_le_real (hA.diff hB) hμad
    (fun x hx => hout x hx.2) (hfA.mono_set sdiff_subset)
  have hhigh : (∫ x in B \ A, f x ∂μ) ≤ c * μ.real (B \ A) := by
    have h := setIntegral_mono_on (hfB.mono_set sdiff_subset)
      (integrableOn_const hμbd : IntegrableOn (fun _ : X => c) (B \ A) μ)
      (hB.diff hA) (fun x hx => hin x hx.1)
    simpa [setIntegral_const,smul_eq_mul,mul_comm] using h
  rw [hdiff] at hlow
  linarith

abbrev E := EuclideanSpace ℝ (Fin 2)

theorem ball_area (r : ℝ) (hr : 0 ≤ r) :
    volume.real (ball (0:E) r) = Real.pi*r^2 := by
  rw [Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- Centered disk second moment via mathlib's polar integration.
The remaining translation identity is treated separately. -/
theorem centered_moment (r : ℝ) (hr : 0 ≤ r) :
    (∫ x in ball (0:E) r, ‖x‖^2) = Real.pi*r^4/2 := by
  let f : ℝ → ℝ := (Iio r).indicator (fun y => y^2)
  have hident : (fun x : E => f ‖x‖) =
      (ball (0:E) r).indicator (fun x => ‖x‖^2) := by
    funext x
    by_cases hx : ‖x‖ < r <;> simp [f,hx,Metric.mem_ball,dist_eq_norm]
  have hp := integral_fun_norm_addHaar (μ := (volume : Measure E)) f
  rw [hident,integral_indicator measurableSet_ball] at hp
  have hdim : Module.finrank ℝ E = 2 := by simp [E]
  rw [hdim,ball_area 1 (by norm_num)] at hp
  have hfun : (fun y : ℝ => y^(2-1:ℕ) • f y) =
      (Iio r).indicator (fun y => y^3) := by
    funext y
    by_cases hy : y < r
    · simp [f,hy,smul_eq_mul,pow_succ,mul_comm]
    · simp [f,hy]
  have hsub : (∫ y in Ioi (0:ℝ), (Iio r).indicator (fun y => y^3) y) =
      ∫ y in Ioo 0 r, y^3 := by
    rw [setIntegral_indicator measurableSet_Iio]
    congr 1 <;> ext y <;> simp [and_comm]
  rw [hfun,hsub,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr] at hp
  rw [integral_pow] at hp
  simp only [nsmul_eq_mul,smul_eq_mul] at hp
  norm_num at hp
  linarith

/-- Arithmetic end of the original area-moment argument. The translated
unit disk formulas and disjoint union formula supply these two sums. -/
theorem moment_of_integrals (n : ℕ) (r : Fin n → ℝ) (I J : ℝ)
    (hI : I = ∑ i, Real.pi*((r i)^2+1/2))
    (hJ : J = Real.pi*(n:ℝ)^2/2) (hcomp : J ≤ I) :
    (n:ℝ)*((n:ℝ)-1)/2 ≤ ∑ i, (r i)^2 := by
  rw [hI,hJ,← Finset.mul_sum,Finset.sum_add_distrib] at hcomp
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hcomp
  by_contra! h
  have hgap : 0 < (n:ℝ)^2/2 - ((∑ i, (r i)^2)+(n:ℝ)/2) := by nlinarith
  have hpos := mul_pos Real.pi_pos hgap
  linarith only [hcomp,hpos]

/-- Exact ceiling comparison used by the stored integer moment table.
An integer cutoff p is safe even if the physical threshold is not an integer. -/
theorem grid_moment {n : ℕ} (x : Fin n → ℝ) (step : ℝ)
    (hs : 0 < step) (p : ℤ)
    (hm : (n:ℝ)*((n:ℝ)-1)/2 ≤ ∑ i, (step*x i)^2)
    (hp : ((p-1:ℤ):ℝ)*step^2 < (n:ℝ)*((n:ℝ)-1)/2) :
    ((p-1:ℤ):ℝ) < ∑ i, (x i)^2 := by
  have he : (∑ i, (step*x i)^2) = step^2*(∑ i, (x i)^2) := by
    simp only [mul_pow,Finset.mul_sum]
  rw [he] at hm
  by_contra! h
  have hle := mul_le_mul_of_nonneg_left h (sq_nonneg step)
  linarith only [hle,hm,hp]


def coarseMoment : Fin 22 → ℤ := ![0,0,5976,17928,35855,59758,89636,125491,167321,215126,268908,328665,394398,466106,543791,627451,717087,812698,914285,1021848,1135387,1254901]
def fineMoment : Fin 22 → ℤ := ![0,0,95612,286835,573669,956115,1434173,2007841,2677122,3442014,4302517,5258632,6310358,7457696,8700645,10039205,11473378,13003161,14628556,16349563,18166181,20078410]

theorem coarse_moment_round (i : Fin 22) :
    ((coarseMoment i-1:ℤ):ℚ)*(CirclePacking21.Table.q/256)^2 <
      (i.val:ℚ)*((i.val:ℚ)-1)/2 ∧
    (i.val:ℚ)*((i.val:ℚ)-1)/2 ≤
      (coarseMoment i:ℚ)*(CirclePacking21.Table.q/256)^2 := by
  fin_cases i <;> norm_num [coarseMoment,CirclePacking21.Table.q]

theorem fine_moment_round (i : Fin 22) :
    ((fineMoment i-1:ℤ):ℚ)*(CirclePacking21.Table.q/1024)^2 <
      (i.val:ℚ)*((i.val:ℚ)-1)/2 ∧
    (i.val:ℚ)*((i.val:ℚ)-1)/2 ≤
      (fineMoment i:ℚ)*(CirclePacking21.Table.q/1024)^2 := by
  fin_cases i <;> norm_num [fineMoment,CirclePacking21.Table.q]

#print axioms coarse_moment_round
#print axioms fine_moment_round
#print axioms rearrange
#print axioms centered_moment
#print axioms moment_of_integrals
#print axioms grid_moment

end CirclePacking21.Moment
