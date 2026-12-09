import CirclePacking21

/-! A direct rational witness for the previously known rounded upper endpoint.
It does not imply exact optimality. The coordinates are independently rounded
outwards from the reconstructed N=21 contact solution. -/

open LeapsInBounds
open LeapsInBounds.CircleInCircle

namespace CirclePacking21

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def witnessCoords : Fin 21 → ℤ × ℤ :=
  ![(1528096606391787, 1696183117447769),
    (-382812094999192, 2286460963676341),
    (-2071232018653610, 1214435701750667),
    (-2182240127864204, -782481222031965),
    (-733975931388903, -2161803815919178),
    (1247566000564811, -1890710524395493),
    (2259169409964088, -165410972754748),
    (4252317475435474, 0),
    (3781985706475730, 1943910498944640),
    (2475033418101435, 3457804721376707),
    (620574104442808, 4206791139667969),
    (-1371163631158341, 4025184990591438),
    (-3059583554812759, 2953159728665764),
    (-4071186964212036, 1227860177025018),
    (-4182195073422630, -769056746757614),
    (-3368051559603877, -2595849110357498),
    (-1808854715629481, -3848408571038022),
    (150482448585732, -4249653979391918),
    (2076531093470214, -3710825047040795),
    (3668260731690864, -2150829401935154),
    (0, 0)]

theorem witness_cap_int (i : Fin 21) :
    (witnessCoords i).1^2 + (witnessCoords i).2^2 ≤ (4252317476000000 : ℤ)^2 := by
  fin_cases i <;> decide

theorem witness_sep_int (i j : Fin 21) (hij : i ≠ j) :
    4*(1000000000000000 : ℤ)^2 ≤
      ((witnessCoords i).1 - (witnessCoords j).1)^2 +
      ((witnessCoords i).2 - (witnessCoords j).2)^2 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

noncomputable def witness (i : Fin 21) : Plane :=
  !₂[((witnessCoords i).1 : ℝ)/1000000000000000,
     ((witnessCoords i).2 : ℝ)/1000000000000000]

theorem witness_cap (i : Fin 21) :
    centerSq (witness i) ≤ ((5252317476 : ℝ)/1000000000 - 1)^2 := by
  have h : ((witnessCoords i).1 : ℝ)^2 + ((witnessCoords i).2 : ℝ)^2 ≤
      (4252317476000000 : ℝ)^2 := by exact_mod_cast witness_cap_int i
  change (((witnessCoords i).1 : ℝ)/1000000000000000)^2 +
    (((witnessCoords i).2 : ℝ)/1000000000000000)^2 ≤ _
  rw [div_pow, div_pow, ← add_div]
  calc
    _ ≤ (4252317476000000 : ℝ)^2 / (1000000000000000 : ℝ)^2 :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by norm_num

theorem witness_sep (i j : Fin 21) (hij : i ≠ j) :
    4 ≤ distanceSq (witness i) (witness j) := by
  have h : 4*(1000000000000000 : ℝ)^2 ≤
      (((witnessCoords i).1 : ℝ) - ((witnessCoords j).1 : ℝ))^2 +
      (((witnessCoords i).2 : ℝ) - ((witnessCoords j).2 : ℝ))^2 := by
    exact_mod_cast witness_sep_int i j hij
  change 4 ≤
    (((witnessCoords i).1 : ℝ)/1000000000000000 -
      ((witnessCoords j).1 : ℝ)/1000000000000000)^2 +
    (((witnessCoords i).2 : ℝ)/1000000000000000 -
      ((witnessCoords j).2 : ℝ)/1000000000000000)^2
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div]
  exact (le_div_iff₀ (by positivity)).2 h

theorem upper_rational : RadicalUpperBound 21 [(5252317476,1)] 1000000000 := by
  have hv : radical [(5252317476,1)] 1000000000 =
      (5252317476 : ℝ)/1000000000 := by norm_num [radical]
  change ∃ c : Fin 21 → Plane, IsPacking (radical [(5252317476,1)] 1000000000) c
  rw [hv]
  exact ⟨witness, packing_of_coordinates (by norm_num) witness_cap witness_sep⟩

#print axioms upper_rational

end CirclePacking21
