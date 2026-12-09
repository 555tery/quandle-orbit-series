import CirclePacking21CoarseTable
import LeapsInBounds.Proofs.CircleInCircleBasic
import LeapsInBounds.Proofs.CircleInCircleFour
import LeapsInBounds.Proofs.CircleInCircleFive
import LeapsInBounds.Proofs.CircleInCircleSix
import LeapsInBounds.Proofs.CircleInCircleSeven
import LeapsInBounds.Proofs.CircleInCircleEight
import LeapsInBounds.Proofs.CircleInCircleNine

/-! Use the upstream certified smaller-packing lower bounds, rather
than assuming the complete archived LOW_RAD table. Entries 10--14
remain explicitly separate obligations. -/
namespace CirclePacking21.PrefixBounds

open LeapsInBounds LeapsInBounds.CircleInCircle LeapsInBounds.Proofs
open CirclePacking21.Table

def lowRad (n : ℕ) : ℚ :=
  ([0,0,1,11547/10000,14142/10000,17013/10000,2,2,23047/10000,
    26131/10000,28130/10000,29238/10000,30296/10000,32360/10000,
    33284/10000] : List ℚ).getD n 0

theorem lower_rad_mono {n : ℕ} {a b : ℝ} (h : LowerBound n b) (hab : a ≤ b) :
    LowerBound n a := by
  intro R c hc
  exact hab.trans (h R c hc)

theorem lower_one : LowerBound 1 (1+(lowRad 1:ℝ)) := by
  apply lower_rad_mono CircleInCircleBasic.lower_one
  norm_num [lowRad,radical]

theorem lower_two : LowerBound 2 (1+(lowRad 2:ℝ)) := by
  apply lower_rad_mono CircleInCircleBasic.lower_two
  norm_num [lowRad,radical]

theorem lower_three : LowerBound 3 (1+(lowRad 3:ℝ)) := by
  apply lower_rad_mono CircleInCircleBasic.lower_three
  have hs : (173205:ℝ)/100000 ≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  norm_num [lowRad,radical]
  linarith

theorem lower_four : LowerBound 4 (1+(lowRad 4:ℝ)) := by
  apply lower_rad_mono CircleInCircleFour.lower_four
  have hs : (14142:ℝ)/10000 ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  norm_num [lowRad,radical]
  linarith

theorem lower_five : LowerBound 5 (1+(lowRad 5:ℝ)) := by
  apply lower_rad_mono CircleInCircleFive.lower_five
  norm_num [lowRad,radical]

theorem lower_six : LowerBound 6 (1+(lowRad 6:ℝ)) := by
  apply lower_rad_mono CircleInCircleSix.lower_six
  norm_num [lowRad,radical]

theorem lower_seven : LowerBound 7 (1+(lowRad 7:ℝ)) := by
  apply lower_rad_mono CircleInCircleSeven.lower_seven
  norm_num [lowRad,radical]

theorem lower_eight : LowerBound 8 (1+(lowRad 8:ℝ)) := by
  apply lower_rad_mono CircleInCircleEight.lower_eight
  norm_num [lowRad,radical]

theorem lower_nine : LowerBound 9 (1+(lowRad 9:ℝ)) := by
  apply lower_rad_mono CircleInCircleNine.lower_nine
  norm_num [lowRad,radical]

theorem certified (n : ℕ) (h1 : 1 ≤ n) (h9 : n ≤ 9) :
    LowerBound n (1+(lowRad n:ℝ)) := by
  interval_cases n
  · exact lower_one
  · exact lower_two
  · exact lower_three
  · exact lower_four
  · exact lower_five
  · exact lower_six
  · exact lower_seven
  · exact lower_eight
  · exact lower_nine

/-- A radius-prefix bound follows from a packing lower bound on the
selected centers, using their actual maximum radius. -/
theorem cap_lower {n : ℕ} (c : Fin n → Plane) (a l : ℝ) (ha : 0 ≤ a)
    (hcap : ∀ i, ‖c i‖ ≤ a)
    (hsep : ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1))
    (hl : LowerBound n (1+l)) : l ≤ a := by
  have hp : IsPacking (1+a) c := by
    refine ⟨by linarith,?_,hsep⟩
    intro i x hx
    rw [Metric.mem_closedBall] at hx ⊢
    have ht := dist_triangle x (c i) (0:Plane)
    rw [dist_zero_right,dist_zero_right] at ht
    rw [dist_zero_right]
    linarith [hcap i]
  have h := hl _ _ hp
  linarith

theorem select_disjoint {n k : ℕ} (c : Fin n → Plane)
    (f : Fin k ↪ Fin n)
    (hsep : ∀ i j, i ≠ j → Disjoint (Metric.ball (c i) 1) (Metric.ball (c j) 1)) :
    ∀ i j : Fin k, i ≠ j → Disjoint (Metric.ball (c (f i)) 1) (Metric.ball (c (f j)) 1) :=
  fun i j hij => hsep (f i) (f j) (fun h => hij (f.injective h))

/-- Checked ceiling direction for every archived smaller-radius cutoff
at the original two grid resolutions. This certifies rounding, not
the mathematical lower bounds in entries 10--14. -/
def coarseRadius (n : Fin 14) : ℤ :=
  (![0,78,90,110,132,155,155,179,202,218,227,235,251,258] : Fin 14 → ℤ) n
def fineRadius (n : Fin 14) : ℤ :=
  (![0,310,358,438,527,619,619,713,808,870,905,937,1001,1030] : Fin 14 → ℤ) n

theorem coarse_radius_round (i : Fin 14) :
    ((coarseRadius i-1:ℤ):ℚ)*(q/256) < lowRad (i.val+1) ∧
    lowRad (i.val+1) ≤ (coarseRadius i:ℚ)*(q/256) := by
  fin_cases i <;> norm_num [coarseRadius,lowRad,q]

theorem fine_radius_round (i : Fin 14) :
    ((fineRadius i-1:ℤ):ℚ)*(q/1024) < lowRad (i.val+1) ∧
    lowRad (i.val+1) ≤ (fineRadius i:ℚ)*(q/1024) := by
  fin_cases i <;> norm_num [fineRadius,lowRad,q]

theorem pair_round_coarse :
    (154:ℚ)*(q/256) < 2 ∧ 2 ≤ 155*(q/256) := by norm_num [q]
theorem pair_round_fine :
    (618:ℚ)*(q/1024) < 2 ∧ 2 ≤ 619*(q/1024) := by norm_num [q]

#print axioms certified
#print axioms cap_lower
#print axioms coarse_radius_round
#print axioms fine_radius_round

end CirclePacking21.PrefixBounds
