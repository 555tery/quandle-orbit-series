import CirclePacking21

/-! Original N=21 rational upper certificate from the SHA-256 pinned archive.
All coordinates and denominator match upper_certificate.json. -/

open LeapsInBounds
open LeapsInBounds.CircleInCircle

namespace CirclePacking21

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def originalWitnessCoords : Fin 21 → ℤ × ℤ :=
  ![(152809660623897719182, 169618311727815060016),
    (-38281209496091097804, 228646096344769516215),
    (-207123201844648648929, 121443570162922321046),
    (-218224012764597978413, -78248122195371677486),
    (-73397593131550509145, -216180381570299784060),
    (124756600044005396265, -189071052420642217306),
    (225916940973817117020, -16541097273820656648),
    (425231747501024229197, 0),
    (378198570609753129428, 194391049875024858911),
    (247503341785393201887, 345780472103092688869),
    (62057410438075062299, 420679113924728996757),
    (-137116363102122468205, 402518499018891967671),
    (-305958355450680019330, 295315972837044772502),
    (-407118696380491740086, 122786017690223211844),
    (-418219507300441069570, -76905674668070786688),
    (-336805155926707180804, -259584911009791338745),
    (-180885471544859600352, -384840857065318122673),
    (15048244857068394556, -424965397896695279171),
    (207653109326256096431, -371082504666971276465),
    (366826071616781307596, -215082942756916121167),
    (0, 0)]

theorem originalWitness_cap_int (i : Fin 21) :
    (originalWitnessCoords i).1^2 + (originalWitnessCoords i).2^2 ≤ (425231747501024229198 : ℤ)^2 := by
  fin_cases i <;> decide

theorem originalWitness_sep_int (i j : Fin 21) (hij : i ≠ j) :
    4*(100000000000000000000 : ℤ)^2 ≤
      ((originalWitnessCoords i).1 - (originalWitnessCoords j).1)^2 +
      ((originalWitnessCoords i).2 - (originalWitnessCoords j).2)^2 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

noncomputable def originalWitness (i : Fin 21) : Plane :=
  !₂[((originalWitnessCoords i).1 : ℝ)/100000000000000000000,
     ((originalWitnessCoords i).2 : ℝ)/100000000000000000000]

theorem originalWitness_cap (i : Fin 21) :
    centerSq (originalWitness i) ≤ ((525231747501024229198 : ℝ)/100000000000000000000 - 1)^2 := by
  have h : ((originalWitnessCoords i).1 : ℝ)^2 + ((originalWitnessCoords i).2 : ℝ)^2 ≤
      (425231747501024229198 : ℝ)^2 := by exact_mod_cast originalWitness_cap_int i
  change (((originalWitnessCoords i).1 : ℝ)/100000000000000000000)^2 +
    (((originalWitnessCoords i).2 : ℝ)/100000000000000000000)^2 ≤ _
  rw [div_pow, div_pow, ← add_div]
  calc
    _ ≤ (425231747501024229198 : ℝ)^2 / (100000000000000000000 : ℝ)^2 :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by norm_num

theorem originalWitness_sep (i j : Fin 21) (hij : i ≠ j) :
    4 ≤ distanceSq (originalWitness i) (originalWitness j) := by
  have h : 4*(100000000000000000000 : ℝ)^2 ≤
      (((originalWitnessCoords i).1 : ℝ) - ((originalWitnessCoords j).1 : ℝ))^2 +
      (((originalWitnessCoords i).2 : ℝ) - ((originalWitnessCoords j).2 : ℝ))^2 := by
    exact_mod_cast originalWitness_sep_int i j hij
  change 4 ≤
    (((originalWitnessCoords i).1 : ℝ)/100000000000000000000 -
      ((originalWitnessCoords j).1 : ℝ)/100000000000000000000)^2 +
    (((originalWitnessCoords i).2 : ℝ)/100000000000000000000 -
      ((originalWitnessCoords j).2 : ℝ)/100000000000000000000)^2
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← add_div]
  exact (le_div_iff₀ (by positivity)).2 h

theorem upper_original : RadicalUpperBound 21 [(525231747501024229198,1)] 100000000000000000000 := by
  have hv : radical [(525231747501024229198,1)] 100000000000000000000 =
      (525231747501024229198 : ℝ)/100000000000000000000 := by norm_num [radical]
  change ∃ c : Fin 21 → Plane, IsPacking (radical [(525231747501024229198,1)] 100000000000000000000) c
  rw [hv]
  exact ⟨originalWitness, packing_of_coordinates (by norm_num) originalWitness_cap originalWitness_sep⟩

#print axioms upper_original

end CirclePacking21
