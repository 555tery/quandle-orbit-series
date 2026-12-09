import CirclePacking21PolarPilot
import CirclePacking21CartesianLocalization

/-! The concrete link from the seven-dimensional radial target box to
the 20-dimensional angular interval certificate. The seven core indices
begin at position 17 in the outer-anchor ordering. -/
namespace CirclePacking21.RadialAngular

open CirclePacking21.Global CirclePacking21.Table
open CirclePacking21.AngularLocalization CirclePacking21.CartesianLocalization

set_option maxHeartbeats 0

def corePos : Fin 7 → Fin 20 := ![17,19,2,5,8,11,14]
def coreAt (i : Fin 20) : Option (Fin 7) :=
  if i = 17 then some 0 else if i = 19 then some 1 else
  if i = 2 then some 2 else if i = 5 then some 3 else
  if i = 8 then some 4 else if i = 11 then some 5 else
  if i = 14 then some 6 else none

theorem coreAt_pos (j : Fin 7) : coreAt (corePos j) = some j := by
  fin_cases j <;> decide

theorem core_posAt (i : Fin 20) (j : Fin 7) (h : coreAt i = some j) :
    corePos j = i := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

noncomputable def lifted (x : Fin 7 → ℝ) (i : Fin 20) : ℝ :=
  match coreAt i with
  | some j => Polar.rad (x j)
  | none => (B : ℝ)

noncomputable def actual (x : Fin 7 → ℝ) (b : ℝ) (i : Fin 20) : ℝ :=
  match coreAt i with
  | some j => Polar.rad (x j)
  | none => b

/-- All endpoint comparisons are exact rational arithmetic. -/
theorem radial_endpoint (j : Fin 7) :
    rlo (corePos j) ≤ radius (TablePilot.target.lo j) ∧
    radius (TablePilot.target.hi j) ≤ rhi (corePos j) := by
  fin_cases j <;> norm_num [rlo,rhi,loN,hiN,corePos,radius,q,grid,TablePilot.target]

theorem outer_endpoint (i : Fin 20) (h : coreAt i = none) :
    rlo i = B ∧ rhi i = B ∧
      actualLo i = 170092699/40000000 ∧ actualHi i = B := by
  fin_cases i <;> first | contradiction |
    norm_num [rlo,rhi,loN,hiN,B,actualLo,actualHi,order]

theorem core_endpoint (j : Fin 7) :
    actualLo (corePos j) = rlo (corePos j) ∧
    actualHi (corePos j) = rhi (corePos j) := by
  fin_cases j <;> norm_num [actualLo,actualHi,corePos,order]

theorem target_radial (x : Fin 7 → ℝ) (hx : InBox TablePilot.target x) (j : Fin 7) :
    (rlo (corePos j) : ℝ) ≤ Polar.rad (x j) ∧
    Polar.rad (x j) ≤ (rhi (corePos j) : ℝ) := by
  have hl : (rlo (corePos j) : ℝ) ≤ (radius (TablePilot.target.lo j) : ℝ) :=
    by exact_mod_cast (radial_endpoint j).1
  have hu : (radius (TablePilot.target.hi j) : ℝ) ≤ (rhi (corePos j) : ℝ) :=
    by exact_mod_cast (radial_endpoint j).2
  rw [Polar.radius_cast] at hl hu
  constructor
  · apply hl.trans
    exact mul_le_mul_of_nonneg_left (hx j).1 Polar.k_pos.le
  · apply le_trans _ hu
    exact mul_le_mul_of_nonneg_left (hx j).2 Polar.k_pos.le

theorem lifted_in (x : Fin 7 → ℝ) (hx : InBox TablePilot.target x) :
    rIn (lifted x) := by
  intro i
  cases h : coreAt i with
  | none =>
    obtain ⟨hl,hu,_,_⟩ := outer_endpoint i h
    simp [lifted,h,hl,hu]
  | some j =>
    have he := core_posAt i j h
    subst i
    simpa [lifted,coreAt_pos] using target_radial x hx j

theorem actual_in (x : Fin 7 → ℝ) (hx : InBox TablePilot.target x)
    (b : ℝ) (hb : 170092699/40000000 ≤ b) (hB : b ≤ (B : ℝ)) :
    ∀ i, (actualLo i : ℝ) ≤ actual x b i ∧ actual x b i ≤ (actualHi i : ℝ) := by
  intro i
  cases h : coreAt i with
  | none =>
    obtain ⟨_,_,hl,hu⟩ := outer_endpoint i h
    simpa [actual,h,hl,hu] using And.intro hb hB
  | some j =>
    have he := core_posAt i j h
    subst i
    obtain ⟨hl,hu⟩ := core_endpoint j
    simpa [actual,coreAt_pos,hl,hu] using target_radial x hx j

/-- The angular and Cartesian bounds follow from the radial target and
the geometric separation conditions, without assuming the radial
intervals of AngularLocalization independently. -/
theorem target_cartesian (x : Fin 7 → ℝ) (hx : InBox TablePilot.target x)
    (b : ℝ) (hb : 170092699/40000000 ≤ b) (hB : b ≤ (B : ℝ))
    (t : Fin 20 → ℝ) (ht0 : t 0 = 0)
    (hs : ∀ i j, i ≠ j →
      0 ≤ arc t i j ∧
      4 ≤ CirclePacking21.Geometry.sqDist (lifted x i) (lifted x j) (Real.cos (arc t i j)))
    (i : Fin 20) (hi : i ≠ 18) :
    |actual x b i*Real.cos (t i)-(nomX i : ℝ)| ≤ 2596/10000000000 ∧
    |actual x b i*Real.sin (t i)-(nomY i : ℝ)| ≤ 2596/10000000000 :=
  cartesian_bounds (lifted x) t (actual x b)
    ⟨lifted_in x hx,ht0,hs⟩ (actual_in x hx b hb hB) i hi

#print axioms target_cartesian

end CirclePacking21.RadialAngular
