import CirclePacking21AngularLocalization
import CirclePacking21TrigError
import CirclePacking21OriginalUpper

/-! Concrete Cartesian estimates for the 19 relevant points, from the
20-point angular localization. The lifted radii at B and the actual
outer radius b are kept distinct. -/
namespace CirclePacking21.CartesianLocalization

open CirclePacking21.AngularLocalization CirclePacking21.TrigError
open CirclePacking21.Table

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def order : Fin 20 → Fin 21 := ![7,8,0,9,10,1,11,12,2,13,14,3,15,16,4,17,18,5,19,6]
def actualLo (i : Fin 20) : ℚ := if (order i).val < 7 then rlo i else 170092699/40000000
def actualHi (i : Fin 20) : ℚ := if (order i).val < 7 then rhi i else B
def rMid (i : Fin 20) : ℚ := (actualLo i+actualHi i)/2
def rErr (i : Fin 20) : ℚ := (actualHi i-actualLo i)/2
def tLo (i : Fin 20) : ℚ := angle (lower i)
def tHi (i : Fin 20) : ℚ := angle (upper i)
def tMid (i : Fin 20) : ℚ := (tLo i+tHi i)/2
def tErr (i : Fin 20) : ℚ := (tHi i-tLo i)/2
def nomX (i : Fin 20) : ℚ := (originalWitnessCoords (order i)).1 / 100000000000000000000
def nomY (i : Fin 20) : ℚ := (originalWitnessCoords (order i)).2 / 100000000000000000000
def estX (i : Fin 20) : ℚ :=
  |rMid i*cos32 (tMid i)-nomX i|+rErr i+rMid i*(tErr i+error32 (tMid i))
def estY (i : Fin 20) : ℚ :=
  |rMid i*sin32 (tMid i)-nomY i|+rErr i+rMid i*(tErr i+error32 (tMid i))

/-- The original rational coordinate estimates, recomputed at degree 32.
The isolated outer disk (position 18) is not used in local optimality. -/
theorem checked_estimates (i : Fin 20) (hi : i ≠ 18) :
    0 ≤ rMid i ∧ 0 ≤ tMid i ∧
    estX i ≤ 2596/10000000000 ∧ estY i ≤ 2596/10000000000 := by
  fin_cases i <;> first | contradiction |
    norm_num [estX,estY,rMid,rErr,tMid,tErr,tLo,tHi,angle,S,actualLo,actualHi,
      order,rlo,rhi,loN,hiN,B,nomX,nomY,originalWitnessCoords,
      lower,upper,cos32,sin32,error32]

theorem angle_bounds (r t : Fin 20 → ℝ) (h : Ordered r t) (i : Fin 20) :
    (tLo i : ℝ) ≤ t i ∧ t i ≤ (tHi i : ℝ) := by
  obtain ⟨hl,hu⟩ := angle_localization r t h i
  constructor
  · have ha : (tLo i : ℝ) = (lower i : ℝ)/10000000000000000 := by
      norm_num [tLo,angle,S]
    rw [ha]
    apply (div_le_iff₀ (show (0:ℝ)<10000000000000000 by norm_num)).2
    linarith
  · have ha : (tHi i : ℝ) = (upper i : ℝ)/10000000000000000 := by
      norm_num [tHi,angle,S]
    rw [ha]
    apply (le_div_iff₀ (show (0:ℝ)<10000000000000000 by norm_num)).2
    linarith

theorem midpoint_error (l u : ℚ) (x : ℝ) (hx : (l : ℝ) ≤ x ∧ x ≤ (u : ℝ)) :
    |x-((l+u)/2 : ℚ)| ≤ (((u-l)/2 : ℚ) : ℝ) := by
  push_cast
  exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- From the lifted angular representation and actual radial bounds to
a real Cartesian estimate. No Taylor or interval oracle is assumed. -/
theorem cartesian_bounds (r t ra : Fin 20 → ℝ) (h : Ordered r t)
    (hr : ∀ i, (actualLo i : ℝ) ≤ ra i ∧ ra i ≤ (actualHi i : ℝ))
    (i : Fin 20) (hi : i ≠ 18) :
    |ra i*Real.cos (t i)-(nomX i : ℝ)| ≤ 2596/10000000000 ∧
    |ra i*Real.sin (t i)-(nomY i : ℝ)| ≤ 2596/10000000000 := by
  obtain ⟨hr0,ht0,hx,hy⟩ := checked_estimates i hi
  have hr0' : (0:ℝ) ≤ (rMid i : ℝ) := by exact_mod_cast hr0
  have ht0' : (0:ℝ) ≤ (tMid i : ℝ) := by exact_mod_cast ht0
  have hr' : |ra i-(rMid i : ℝ)| ≤ (rErr i : ℝ) :=
    midpoint_error _ _ _ (hr i)
  have ht' : |t i-(tMid i : ℝ)| ≤ (tErr i : ℝ) :=
    midpoint_error _ _ _ (angle_bounds r t h i)
  have hx' : ((estX i : ℚ) : ℝ) ≤ ((2596/10000000000 : ℚ) : ℝ) := by exact_mod_cast hx
  have hy' : ((estY i : ℚ) : ℝ) ≤ ((2596/10000000000 : ℚ) : ℝ) := by exact_mod_cast hy
  unfold estX at hx'
  unfold estY at hy'
  push_cast at hx' hy'
  rw [cos32_cast,error32_cast] at hx'
  rw [sin32_cast,error32_cast] at hy'
  constructor
  · exact (cosine_coordinate _ _ _ _ _ _ _ hr0' ht0' hr' ht').trans hx'
  · exact (sine_coordinate _ _ _ _ _ _ _ hr0' ht0' hr' ht').trans hy'

#print axioms cartesian_bounds

end CirclePacking21.CartesianLocalization
