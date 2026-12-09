import Mathlib

/-! Absolute Taylor remainder of degree 32 is sufficient for the
Cartesian localization radius 10^-5. The archived degree-80 estimates
were recomputed independently with this smaller polynomial. -/
namespace CirclePacking21.TrigError

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def error32 {K : Type*} [Field K] (x : K) : K := x^33 / 8683317618811886495518194401280000000

def cos32 {K : Type*} [Field K] (x : K) : K :=
  x^0 / 1 - x^2 / 2 + x^4 / 24 - x^6 / 720 + x^8 / 40320 - x^10 / 3628800 + x^12 / 479001600 - x^14 / 87178291200 + x^16 / 20922789888000 - x^18 / 6402373705728000 + x^20 / 2432902008176640000 - x^22 / 1124000727777607680000 + x^24 / 620448401733239439360000 - x^26 / 403291461126605635584000000 + x^28 / 304888344611713860501504000000 - x^30 / 265252859812191058636308480000000 + x^32 / 263130836933693530167218012160000000

theorem cos32_error (x : ℝ) (hx : 0 ≤ x) :
    |Real.cos x - cos32 x| ≤ error32 x := by
  rcases eq_or_lt_of_le hx with hz | hpos
  · subst x
    norm_num [cos32,error32]
  have hcd : ContDiff ℝ (↑(33 : ℕ)) Real.cos := Real.contDiff_cos
  obtain ⟨y,hy,hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.cos) (n := 32) (x₀ := 0) (x := x) (ne_of_lt hpos)
    hcd.contDiffOn
  have hdy : |iteratedDeriv (32+1) Real.cos y| ≤ 1 := by
    change |iteratedDeriv (2*16+1) Real.cos y| ≤ 1
    rw [Real.iteratedDeriv_odd_cos]
    simpa using Real.abs_sin_le_one y
  have hnonneg : 0 ≤ (Nat.factorial (32+1) : ℝ) := by positivity
  have hbound : |Real.cos x - taylorWithinEval Real.cos 32 (Set.uIcc 0 x) 0 x| ≤
      x^(32+1) / (Nat.factorial (32+1) : ℝ) := by
    rw [hrem,sub_zero,abs_div,abs_mul,abs_pow,abs_of_nonneg hx,abs_of_nonneg hnonneg]
    apply div_le_div_of_nonneg_right _ hnonneg
    simpa using mul_le_mul_of_nonneg_right hdy (pow_nonneg hx (32+1))
  have hunique : UniqueDiffOn ℝ (Set.uIcc (0:ℝ) x) :=
    uniqueDiffOn_uIcc (ne_of_lt hpos)
  have hwithin (k : ℕ) : iteratedDerivWithin k Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv k Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hunique
      (Real.contDiff_cos.contDiffAt) (by simp)
  have d0 : iteratedDeriv 0 Real.cos 0 = (1 : ℝ) := by simp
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
  have heq : taylorWithinEval Real.cos 32 (Set.uIcc 0 x) 0 x = cos32 x := by
    rw [taylor_within_apply]
    simp only [hwithin,sub_zero,smul_eq_mul,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23,d24,d25,d26,d27,d28,d29,d30,d31,d32,cos32,Nat.factorial]
    <;> ring
  rw [heq] at hbound
  norm_num [error32,Nat.factorial] at hbound ⊢ <;> exact hbound

theorem cos32_cast (a : ℚ) : ((cos32 a : ℚ) : ℝ) = cos32 (a : ℝ) := by
  simp [cos32]

def sin32 {K : Type*} [Field K] (x : K) : K :=
  x^1 / 1 - x^3 / 6 + x^5 / 120 - x^7 / 5040 + x^9 / 362880 - x^11 / 39916800 + x^13 / 6227020800 - x^15 / 1307674368000 + x^17 / 355687428096000 - x^19 / 121645100408832000 + x^21 / 51090942171709440000 - x^23 / 25852016738884976640000 + x^25 / 15511210043330985984000000 - x^27 / 10888869450418352160768000000 + x^29 / 8841761993739701954543616000000 - x^31 / 8222838654177922817725562880000000

theorem sin32_error (x : ℝ) (hx : 0 ≤ x) :
    |Real.sin x - sin32 x| ≤ error32 x := by
  rcases eq_or_lt_of_le hx with hz | hpos
  · subst x
    norm_num [sin32,error32]
  have hcd : ContDiff ℝ (↑(33 : ℕ)) Real.sin := Real.contDiff_sin
  obtain ⟨y,hy,hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.sin) (n := 32) (x₀ := 0) (x := x) (ne_of_lt hpos)
    hcd.contDiffOn
  have hdy : |iteratedDeriv (32+1) Real.sin y| ≤ 1 := by
    change |iteratedDeriv (2*16+1) Real.sin y| ≤ 1
    rw [Real.iteratedDeriv_odd_sin]
    simpa using Real.abs_cos_le_one y
  have hnonneg : 0 ≤ (Nat.factorial (32+1) : ℝ) := by positivity
  have hbound : |Real.sin x - taylorWithinEval Real.sin 32 (Set.uIcc 0 x) 0 x| ≤
      x^(32+1) / (Nat.factorial (32+1) : ℝ) := by
    rw [hrem,sub_zero,abs_div,abs_mul,abs_pow,abs_of_nonneg hx,abs_of_nonneg hnonneg]
    apply div_le_div_of_nonneg_right _ hnonneg
    simpa using mul_le_mul_of_nonneg_right hdy (pow_nonneg hx (32+1))
  have hunique : UniqueDiffOn ℝ (Set.uIcc (0:ℝ) x) :=
    uniqueDiffOn_uIcc (ne_of_lt hpos)
  have hwithin (k : ℕ) : iteratedDerivWithin k Real.sin (Set.uIcc 0 x) 0 =
      iteratedDeriv k Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hunique
      (Real.contDiff_sin.contDiffAt) (by simp)
  have d0 : iteratedDeriv 0 Real.sin 0 = (0 : ℝ) := by simp
  have d1 : iteratedDeriv 1 Real.sin 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 0 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d2 : iteratedDeriv 2 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d3 : iteratedDeriv 3 Real.sin 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 1 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d4 : iteratedDeriv 4 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 2) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d5 : iteratedDeriv 5 Real.sin 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 2 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d6 : iteratedDeriv 6 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 3) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d7 : iteratedDeriv 7 Real.sin 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 3 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d8 : iteratedDeriv 8 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 4) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d9 : iteratedDeriv 9 Real.sin 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 4 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d10 : iteratedDeriv 10 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 5) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d11 : iteratedDeriv 11 Real.sin 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 5 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d12 : iteratedDeriv 12 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 6) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d13 : iteratedDeriv 13 Real.sin 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 6 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d14 : iteratedDeriv 14 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 7) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d15 : iteratedDeriv 15 Real.sin 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 7 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d16 : iteratedDeriv 16 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 8) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d17 : iteratedDeriv 17 Real.sin 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 8 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d18 : iteratedDeriv 18 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 9) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d19 : iteratedDeriv 19 Real.sin 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 9 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d20 : iteratedDeriv 20 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 10) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d21 : iteratedDeriv 21 Real.sin 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 10 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d22 : iteratedDeriv 22 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 11) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d23 : iteratedDeriv 23 Real.sin 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 11 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d24 : iteratedDeriv 24 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 12) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d25 : iteratedDeriv 25 Real.sin 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 12 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d26 : iteratedDeriv 26 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 13) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d27 : iteratedDeriv 27 Real.sin 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 13 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d28 : iteratedDeriv 28 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 14) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d29 : iteratedDeriv 29 Real.sin 0 = (1 : ℝ) := by
    change iteratedDeriv (2 * 14 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d30 : iteratedDeriv 30 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 15) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have d31 : iteratedDeriv 31 Real.sin 0 = (-1 : ℝ) := by
    change iteratedDeriv (2 * 15 + 1) Real.sin 0 = _
    rw [Real.iteratedDeriv_odd_sin] <;> norm_num
  have d32 : iteratedDeriv 32 Real.sin 0 = (0 : ℝ) := by
    change iteratedDeriv (2 * 16) Real.sin 0 = _
    rw [Real.iteratedDeriv_even_sin] <;> norm_num
  have heq : taylorWithinEval Real.sin 32 (Set.uIcc 0 x) 0 x = sin32 x := by
    rw [taylor_within_apply]
    simp only [hwithin,sub_zero,smul_eq_mul,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20,d21,d22,d23,d24,d25,d26,d27,d28,d29,d30,d31,d32,sin32,Nat.factorial]
    <;> ring
  rw [heq] at hbound
  norm_num [error32,Nat.factorial] at hbound ⊢ <;> exact hbound

theorem sin32_cast (a : ℚ) : ((sin32 a : ℚ) : ℝ) = sin32 (a : ℝ) := by
  simp [sin32]


theorem error32_cast (a : ℚ) : ((error32 a : ℚ) : ℝ) = error32 (a : ℝ) := by
  simp [error32]

/-- The exact error decomposition used in angle_localize.py. -/
theorem coordinate_bound (f : ℝ → ℝ) (r r0 theta t v x dr dt er : ℝ)
    (hr0 : 0 ≤ r0) (hf : |f theta| ≤ 1)
    (hr : |r-r0| ≤ dr) (ht : |theta-t| ≤ dt)
    (hlip : |f theta-f t| ≤ |theta-t|)
    (he : |f t-v| ≤ er) :
    |r*f theta-x| ≤ |r0*v-x| + dr+r0*(dt+er) := by
  have h₁ : |r*f theta-r0*f theta| ≤ dr := by
    rw [show r*f theta-r0*f theta = (r-r0)*f theta by ring,abs_mul]
    calc
      |r-r0| * |f theta| ≤ |r-r0| * 1 :=
        mul_le_mul_of_nonneg_left hf (abs_nonneg _)
      _ ≤ dr := by simpa using hr
  have h₂ : |r0*f theta-r0*v| ≤ r0*(dt+er) := by
    rw [show r0*f theta-r0*v = r0*(f theta-v) by ring,abs_mul,abs_of_nonneg hr0]
    apply mul_le_mul_of_nonneg_left _ hr0
    exact (abs_sub_le (f theta) (f t) v).trans (add_le_add (hlip.trans ht) he)
  have h₃ := abs_sub_le (r*f theta) (r0*f theta) x
  have h₄ := abs_sub_le (r0*f theta) (r0*v) x
  linarith

theorem cosine_coordinate (r r0 theta t x dr dt : ℝ)
    (hr0 : 0 ≤ r0) (ht0 : 0 ≤ t)
    (hr : |r-r0| ≤ dr) (ht : |theta-t| ≤ dt) :
    |r*Real.cos theta-x| ≤ |r0*cos32 t-x| + dr+r0*(dt+error32 t) :=
  coordinate_bound Real.cos r r0 theta t (cos32 t) x dr dt (error32 t)
    hr0 (Real.abs_cos_le_one theta) hr ht (Real.abs_cos_sub_cos_le theta t)
    (cos32_error t ht0)

theorem sine_coordinate (r r0 theta t x dr dt : ℝ)
    (hr0 : 0 ≤ r0) (ht0 : 0 ≤ t)
    (hr : |r-r0| ≤ dr) (ht : |theta-t| ≤ dt) :
    |r*Real.sin theta-x| ≤ |r0*sin32 t-x| + dr+r0*(dt+error32 t) :=
  coordinate_bound Real.sin r r0 theta t (sin32 t) x dr dt (error32 t)
    hr0 (Real.abs_sin_le_one theta) hr ht (Real.abs_sin_sub_sin_le theta t)
    (sin32_error t ht0)

#print axioms cosine_coordinate
#print axioms sine_coordinate

end CirclePacking21.TrigError
