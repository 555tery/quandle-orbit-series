import Mathlib

/-! Exact polynomial lower bounds for the cosine tables in the original
N=21 archive. The coarse table uses degree 22, the high-resolution
localization uses degree 38. No floating point trigonometry is trusted. -/

namespace CirclePacking21.Cosine

def poly22 {K : Type*} [Field K] (x : K) : K :=
  x^0 / 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 + x^12 / 479001600 - x^14 / 87178291200 + x^16 / 20922789888000 - x^18 / 6402373705728000 + x^20 / 2432902008176640000 - x^22 / 1124000727777607680000

theorem poly22_le_cos (x : ℝ) (hx : 0 ≤ x) (hpi : x ≤ Real.pi) :
    poly22 x ≤ Real.cos x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    norm_num [poly22]
  have hcd : ContDiff ℝ (↑(23 : ℕ)) Real.cos := Real.contDiff_cos
  obtain ⟨y, hy, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 22) (x₀ := 0) (x := x) (ne_of_lt hpos)
    (by exact hcd.contDiffOn)
  have hy' : y ∈ Set.Ioo 0 x := by simpa [Set.uIoo_of_le hx] using hy
  have hdy : iteratedDeriv (22 + 1) Real.cos y = Real.sin y := by
    have h := congrFun (Real.iteratedDeriv_odd_cos 11) y
    norm_num at h ⊢ <;> exact h
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hy'.1.le (hy'.2.le.trans hpi)
  rw [hdy, sub_zero] at hrem
  have hnonneg : 0 ≤ Real.cos x -
      taylorWithinEval Real.cos 22 (Set.uIcc 0 x) 0 x := by
    rw [hrem]
    positivity
  have hunique : UniqueDiffOn ℝ (Set.uIcc (0:ℝ) x) :=
    uniqueDiffOn_uIcc (ne_of_lt hpos)
  have hwithin (k : ℕ) : iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv k Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hunique
      (Real.contDiff_cos.contDiffAt) (by simp)
  have d0 : iteratedDeriv 0 Real.cos 0 = (1 : ℝ) := by
    simp
  have d1 : iteratedDeriv 1 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 0 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d2 : iteratedDeriv 2 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d3 : iteratedDeriv 3 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 1 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d4 : iteratedDeriv 4 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 2) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d5 : iteratedDeriv 5 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 2 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d6 : iteratedDeriv 6 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 3) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d7 : iteratedDeriv 7 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 3 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d8 : iteratedDeriv 8 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 4) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d9 : iteratedDeriv 9 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 4 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d10 : iteratedDeriv 10 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 5) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d11 : iteratedDeriv 11 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 5 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d12 : iteratedDeriv 12 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 6) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d13 : iteratedDeriv 13 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 6 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d14 : iteratedDeriv 14 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 7) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d15 : iteratedDeriv 15 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 7 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d16 : iteratedDeriv 16 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 8) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d17 : iteratedDeriv 17 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 8 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d18 : iteratedDeriv 18 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 9) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d19 : iteratedDeriv 19 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 9 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d20 : iteratedDeriv 20 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 10) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d21 : iteratedDeriv 21 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 10 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d22 : iteratedDeriv 22 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 11) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have heq : taylorWithinEval Real.cos 22 (Set.uIcc 0 x) 0 x = poly22 x := by
    rw [taylor_within_apply]
    simp only [hwithin, sub_zero, smul_eq_mul, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, poly22, Nat.factorial]
    <;> ring
  rw [heq] at hnonneg
  linarith

theorem poly22_cast (q : ℚ) : ((poly22 q : ℚ) : ℝ) = poly22 (q : ℝ) := by
  simp [poly22]

def poly38 {K : Type*} [Field K] (x : K) : K :=
  x^0 / 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 + x^12 / 479001600 - x^14 / 87178291200 + x^16 / 20922789888000 - x^18 / 6402373705728000 + x^20 / 2432902008176640000 - x^22 / 1124000727777607680000 + x^24 / 620448401733239439360000 - x^26 / 403291461126605635584000000 + x^28 / 304888344611713860501504000000 - x^30 / 265252859812191058636308480000000 + x^32 / 263130836933693530167218012160000000 - x^34 / 295232799039604140847618609643520000000 + x^36 / 371993326789901217467999448150835200000000 - x^38 / 523022617466601111760007224100074291200000000

theorem poly38_le_cos (x : ℝ) (hx : 0 ≤ x) (hpi : x ≤ Real.pi) :
    poly38 x ≤ Real.cos x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    norm_num [poly38]
  have hcd : ContDiff ℝ (↑(39 : ℕ)) Real.cos := Real.contDiff_cos
  obtain ⟨y, hy, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 38) (x₀ := 0) (x := x) (ne_of_lt hpos)
    (by exact hcd.contDiffOn)
  have hy' : y ∈ Set.Ioo 0 x := by simpa [Set.uIoo_of_le hx] using hy
  have hdy : iteratedDeriv (38 + 1) Real.cos y = Real.sin y := by
    have h := congrFun (Real.iteratedDeriv_odd_cos 19) y
    norm_num at h ⊢ <;> exact h
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hy'.1.le (hy'.2.le.trans hpi)
  rw [hdy, sub_zero] at hrem
  have hnonneg : 0 ≤ Real.cos x -
      taylorWithinEval Real.cos 38 (Set.uIcc 0 x) 0 x := by
    rw [hrem]
    positivity
  have hunique : UniqueDiffOn ℝ (Set.uIcc (0:ℝ) x) :=
    uniqueDiffOn_uIcc (ne_of_lt hpos)
  have hwithin (k : ℕ) : iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv k Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hunique
      (Real.contDiff_cos.contDiffAt) (by simp)
  have d0 : iteratedDeriv 0 Real.cos 0 = (1 : ℝ) := by
    simp
  have d1 : iteratedDeriv 1 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 0 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d2 : iteratedDeriv 2 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d3 : iteratedDeriv 3 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 1 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d4 : iteratedDeriv 4 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 2) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d5 : iteratedDeriv 5 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 2 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d6 : iteratedDeriv 6 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 3) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d7 : iteratedDeriv 7 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 3 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d8 : iteratedDeriv 8 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 4) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d9 : iteratedDeriv 9 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 4 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d10 : iteratedDeriv 10 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 5) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d11 : iteratedDeriv 11 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 5 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d12 : iteratedDeriv 12 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 6) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d13 : iteratedDeriv 13 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 6 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d14 : iteratedDeriv 14 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 7) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d15 : iteratedDeriv 15 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 7 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d16 : iteratedDeriv 16 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 8) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d17 : iteratedDeriv 17 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 8 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d18 : iteratedDeriv 18 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 9) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d19 : iteratedDeriv 19 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 9 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d20 : iteratedDeriv 20 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 10) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d21 : iteratedDeriv 21 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 10 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d22 : iteratedDeriv 22 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 11) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d23 : iteratedDeriv 23 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 11 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d24 : iteratedDeriv 24 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 12) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d25 : iteratedDeriv 25 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 12 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d26 : iteratedDeriv 26 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 13) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d27 : iteratedDeriv 27 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 13 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d28 : iteratedDeriv 28 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 14) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d29 : iteratedDeriv 29 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 14 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d30 : iteratedDeriv 30 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 15) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d31 : iteratedDeriv 31 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 15 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d32 : iteratedDeriv 32 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 16) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d33 : iteratedDeriv 33 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 16 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d34 : iteratedDeriv 34 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 17) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d35 : iteratedDeriv 35 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 17 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d36 : iteratedDeriv 36 Real.cos 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 18) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have d37 : iteratedDeriv 37 Real.cos 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 18 + 1) Real.cos 0 = _
    rw [Real.iteratedDeriv_odd_cos] <;> norm_num
  have d38 : iteratedDeriv 38 Real.cos 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 19) Real.cos 0 = _
    rw [Real.iteratedDeriv_even_cos] <;> norm_num
  have heq : taylorWithinEval Real.cos 38 (Set.uIcc 0 x) 0 x = poly38 x := by
    rw [taylor_within_apply]
    simp only [hwithin, sub_zero, smul_eq_mul, Finset.sum_range_succ,
      Finset.sum_range_zero]
    norm_num [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, poly38, Nat.factorial]
    <;> ring
  rw [heq] at hnonneg
  linarith

theorem poly38_cast (q : ℚ) : ((poly38 q : ℚ) : ℝ) = poly38 (q : ℝ) := by
  simp [poly38]


theorem tau8 : 2 * Real.pi * 10^8 ≤ (628318531 : ℝ) := by
  linarith [Real.pi_lt_d20]

theorem tau16 : 2 * Real.pi * 10^16 ≤ (62831853071795865 : ℝ) := by
  linarith [Real.pi_lt_d20]

/-- Exact rational cosine-law lower-angle certificate, degree 38.
The angle and cosine bound are rational; the analytic conclusion is real. -/
theorem rat38_sound (a c : ℚ) (ha : 0 ≤ a)
    (hpi : a ≤ (314159265358979323846 / 100000000000000000000 : ℚ))
    (hc : c ≤ poly38 a) : (c : ℝ) ≤ Real.cos (a : ℝ) := by
  have h1 : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ (314159265358979323846 / 100000000000000000000 : ℝ) := by
    have h' : (a : ℝ) ≤ ((314159265358979323846 / 100000000000000000000 : ℚ) : ℝ) := by
      exact_mod_cast hpi
    norm_num at h' ⊢
    exact h'
  have h3 : (c : ℝ) ≤ (poly38 a : ℚ) := by exact_mod_cast hc
  rw [poly38_cast] at h3
  have hpi' : (a : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  exact h3.trans (poly38_le_cos _ h1 hpi')

end CirclePacking21.Cosine
