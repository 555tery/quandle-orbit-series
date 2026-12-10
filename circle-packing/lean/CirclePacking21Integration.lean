import CirclePacking21RootPacking
import CirclePacking21CartesianLocalization
import CirclePacking21LocalOptimality
import CirclePacking21RadialAngular
import CirclePacking21LayerProjection

/-! Integration of the local certificate. The only global hypothesis in
the final conditional theorem is an ordered, localized packing witness.
Neither root existence nor local minimality is a global premise. -/
namespace CirclePacking21.Integration

open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.LocalVector
open CirclePacking21.DataBridge
open CirclePacking21.RootPacking
open CirclePacking21.AngularLocalization
open CirclePacking21.CartesianLocalization

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def encode (z : Framework) : V := ![(z.center 0).1,(z.center 0).2,(z.center 1).1,(z.center 1).2,(z.center 2).1,(z.center 2).2,(z.center 3).1,(z.center 3).2,(z.center 4).1,(z.center 4).2,(z.center 5).1,(z.center 5).2,(z.center 6).1,(z.center 6).2,(z.center 8).1,(z.center 8).2,(z.center 9).1,(z.center 9).2,(z.center 10).1,(z.center 10).2,(z.center 11).1,(z.center 11).2,(z.center 12).1,(z.center 12).2,(z.center 13).1,(z.center 13).2,(z.center 14).1,(z.center 14).2,(z.center 15).1,(z.center 15).2,(z.center 16).1,(z.center 16).2,(z.center 17).1,(z.center 17).2,(z.center 18).1,(z.center 18).2,z.b]

theorem encode_radius (z : Framework) : encode z 36 = z.b := rfl

theorem decode_encode (z : Framework) (ha : z.center 7 = (z.b,0)) :
    decode (encode z) = z := by
  have hc : (decode (encode z)).center = z.center := by
    funext i
    fin_cases i <;> simp [decode,coord,index,encode,ha]
  have hb : (decode (encode z)).b = z.b := rfl
  calc
    decode (encode z) = ⟨(decode (encode z)).center,(decode (encode z)).b⟩ := rfl
    _ = ⟨z.center,z.b⟩ := by rw [hc,hb]
    _ = z := rfl

def lift (i : Fin 19) : Fin 21 := ⟨i.val,i.isLt.trans (by decide)⟩
noncomputable def nom : Framework :=
  ⟨fun i => (refX (lift i),refY (lift i)),refX 7⟩

theorem encode_close (z : Framework) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ i : Fin 19, |(z.center i).1-(nom.center i).1| ≤ e)
    (hy : ∀ i : Fin 19, |(z.center i).2-(nom.center i).2| ≤ e)
    (hb : |z.b-nom.b| ≤ e) :
    ‖encode z-encode nom‖ ≤ e := by
  apply (pi_norm_le_iff_of_nonneg he).2
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact hx 0
  · exact hy 0
  · exact hx 1
  · exact hy 1
  · exact hx 2
  · exact hy 2
  · exact hx 3
  · exact hy 3
  · exact hx 4
  · exact hy 4
  · exact hx 5
  · exact hy 5
  · exact hx 6
  · exact hy 6
  · exact hx 8
  · exact hy 8
  · exact hx 9
  · exact hy 9
  · exact hx 10
  · exact hy 10
  · exact hx 11
  · exact hy 11
  · exact hx 12
  · exact hy 12
  · exact hx 13
  · exact hy 13
  · exact hx 14
  · exact hy 14
  · exact hx 15
  · exact hy 15
  · exact hx 16
  · exact hy 16
  · exact hx 17
  · exact hy 17
  · exact hx 18
  · exact hy 18
  · exact hb

theorem nominal_close : ‖encode nom-c‖ ≤ 1/10^15 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i <;>
    norm_num [encode,nom,lift,refX,refY,originalWitnessCoords,c,Data.xN,Data.D]

def pos (i : Fin 19) : Fin 20 := ![2,5,8,11,14,17,19,0,1,3,4,6,7,9,10,12,13,15,16] i

theorem pos_order (i : Fin 19) : order (pos i) = lift i := by
  fin_cases i <;> decide

theorem pos_ne (i : Fin 19) : pos i ≠ 18 := by
  fin_cases i <;> decide

/-- A framework represented by the checked angular and radial intervals
is automatically in the smaller ball required by the direct sign proof. -/
theorem localized_vector (z : Framework) (r t ra : Fin 20 → ℝ)
    (hz : LocalFeasible z) (ht : Ordered r t)
    (hr : ∀ i, (actualLo i : ℝ) ≤ ra i ∧ ra i ≤ (actualHi i : ℝ))
    (hxy : ∀ i : Fin 19, z.center i =
      (ra (pos i)*Real.cos (t (pos i)),ra (pos i)*Real.sin (t (pos i)))) :
    ‖encode z-c‖ ≤ 1/10^6 := by
  have hx (i : Fin 19) : |(z.center i).1-(nom.center i).1| ≤ 2596/10000000000 := by
    have h := (cartesian_bounds r t ra ht hr (pos i) (pos_ne i)).1
    rw [hxy]
    simpa [nom,nomX,refX,pos_order] using h
  have hy (i : Fin 19) : |(z.center i).2-(nom.center i).2| ≤ 2596/10000000000 := by
    have h := (cartesian_bounds r t ra ht hr (pos i) (pos_ne i)).2
    rw [hxy]
    simpa [nom,nomY,refY,pos_order] using h
  have hb : |z.b-nom.b| ≤ 2596/10000000000 := by
    simpa [hz.anchor,nom,lift] using hx 7
  have he := encode_close z (2596/10000000000) (by norm_num) hx hy hb
  have htri := norm_add_le (encode z-encode nom) (encode nom-c)
  have hid : encode z-encode nom+(encode nom-c) = encode z-c := by abel
  rw [hid] at htri
  linarith [nominal_close]


/-- Recover the actual (not enlarged) local framework from the
canonical 20-point polar representation. The unused outer disk is
dropped by pos; no contact equality is imposed on the core disks. -/
noncomputable def polarFramework (x : Fin 7 → ℝ) (b : ℝ)
    (t : Fin 20 → ℝ) : Framework :=
  ⟨fun i => (RadialAngular.actual x b (pos i)*Real.cos (t (pos i)),
    RadialAngular.actual x b (pos i)*Real.sin (t (pos i))), b⟩

theorem pos_injective : Function.Injective pos := by
  intro i j h
  have hh : lift i = lift j := by
    rw [← pos_order i, ← pos_order j,h]
  apply Fin.ext
  exact congrArg (fun k : Fin 21 => k.val) hh

theorem pos_wall (i : Fin 19) (hi : 7 ≤ i.val) :
    RadialAngular.coreAt (pos i) = none := by
  fin_cases i <;> norm_num at hi <;> decide

theorem polar_gap (r s a b : ℝ) :
    (r*Real.cos a-s*Real.cos b)^2+(r*Real.sin a-s*Real.sin b)^2 =
      CirclePacking21.Geometry.sqDist r s (Real.cos (b-a)) := by
  rw [CirclePacking21.Geometry.sqDist,Real.cos_sub]
  linear_combination r^2 * Real.sin_sq_add_cos_sq a +
    s^2 * Real.sin_sq_add_cos_sq b

theorem framework_feasible (x : Fin 7 → ℝ) (b : ℝ) (t : Fin 20 → ℝ)
    (ht : t 0 = 0)
    (hsep : ∀ i j, i ≠ j → 4 ≤ CirclePacking21.Geometry.sqDist
      (RadialAngular.actual x b i) (RadialAngular.actual x b j)
      (Real.cos (t j-t i))) :
    LocalFeasible (polarFramework x b t) := by
  constructor
  · intro i j hij
    change 4 ≤
      (RadialAngular.actual x b (pos i)*Real.cos (t (pos i))-
        RadialAngular.actual x b (pos j)*Real.cos (t (pos j)))^2+
      (RadialAngular.actual x b (pos i)*Real.sin (t (pos i))-
        RadialAngular.actual x b (pos j)*Real.sin (t (pos j)))^2
    rw [polar_gap]
    exact hsep _ _ (fun h => hij (pos_injective h))
  · intro i hi
    have hw := pos_wall i (by omega)
    change (RadialAngular.actual x b (pos i)*Real.cos (t (pos i)))^2+
      (RadialAngular.actual x b (pos i)*Real.sin (t (pos i)))^2 = b^2
    simp only [RadialAngular.actual,hw]
    linear_combination b^2 * Real.sin_sq_add_cos_sq (t (pos i))
  · have hw := pos_wall (7 : Fin 19) (by decide)
    change (RadialAngular.actual x b (pos 7)*Real.cos (t (pos 7)),
      RadialAngular.actual x b (pos 7)*Real.sin (t (pos 7))) = (b,0)
    rw [show pos 7 = 0 by decide]
    simp [RadialAngular.actual,show RadialAngular.coreAt (0 : Fin 20) = none by decide,ht]

/-- The radial target has only small core radii. Hence lifting the
actual walls from b to B is legitimate, even for a replacement packing
created by the origin rule. -/
theorem target_core_small (x : Fin 7 → ℝ)
    (hx : CirclePacking21.Global.InBox CirclePacking21.TablePilot.target x)
    (j : Fin 7) : CirclePacking21.Polar.rad (x j) ≤ 3 := by
  apply (RadialAngular.target_radial x hx j).2.trans
  fin_cases j <;> norm_num [RadialAngular.corePos,rhi,hiN]

theorem target_actual_lift (x : Fin 7 → ℝ)
    (hx : CirclePacking21.Global.InBox CirclePacking21.TablePilot.target x)
    (b : ℝ) (hb : 170092699/40000000 ≤ b) (hB : b ≤ (CirclePacking21.Table.B:ℝ))
    (i : Fin 20) :
    (0 ≤ RadialAngular.actual x b i ∧ RadialAngular.actual x b i ≤ b) ∧
    CirclePacking21.LayerProjection.lift b (CirclePacking21.Table.B:ℝ)
      (RadialAngular.actual x b i) = RadialAngular.lifted x i := by
  have hb0 : 2 < b := by linarith
  have hb3 : 3 < CirclePacking21.LayerProjection.threshold b := by
    have h := CirclePacking21.LayerProjection.threshold_mono
      (show (0:ℝ) < 170092699/40000000 by norm_num) hb
    exact lt_of_lt_of_le (by norm_num [CirclePacking21.LayerProjection.threshold]) h
  cases hi : RadialAngular.coreAt i with
  | none =>
    have hth : CirclePacking21.LayerProjection.threshold b ≤ b := by
      unfold CirclePacking21.LayerProjection.threshold
      exact sub_le_self _ (by positivity)
    simp [RadialAngular.actual,RadialAngular.lifted,hi,
      CirclePacking21.LayerProjection.lift,hth,show 0 ≤ b by linarith]
  | some j =>
    have hs := target_core_small x hx j
    have h0 : 0 ≤ CirclePacking21.Polar.rad (x j) := by
      have hl := (RadialAngular.target_radial x hx j).1
      exact (show (0:ℝ) ≤ (rlo (RadialAngular.corePos j):ℝ) by
        exact_mod_cast lo_nonneg (RadialAngular.corePos j)).trans hl
    have hth : ¬ CirclePacking21.LayerProjection.threshold b ≤
        CirclePacking21.Polar.rad (x j) := by linarith
    simp [RadialAngular.actual,RadialAngular.lifted,hi,
      CirclePacking21.LayerProjection.lift,hth,h0,show CirclePacking21.Polar.rad (x j) ≤ b by linarith]

theorem target_ordered_of_actual (x : Fin 7 → ℝ)
    (hx : CirclePacking21.Global.InBox CirclePacking21.TablePilot.target x)
    (b : ℝ) (hb : 170092699/40000000 ≤ b) (hB : b ≤ (CirclePacking21.Table.B:ℝ))
    (t : Fin 20 → ℝ) (ht : t 0 = 0)
    (hangle : ∀ i j, i ≠ j → 0 ≤ arc t i j)
    (hsep : ∀ i j, i ≠ j → 4 ≤ CirclePacking21.Geometry.sqDist
      (RadialAngular.actual x b i) (RadialAngular.actual x b j)
      (Real.cos (t j-t i))) :
    Ordered (RadialAngular.lifted x) t := by
  refine ⟨RadialAngular.lifted_in x hx,ht,?_⟩
  intro i j hij
  refine ⟨hangle i j hij,?_⟩
  have hi := target_actual_lift x hx b hb hB i
  have hj := target_actual_lift x hx b hb hB j
  have h := CirclePacking21.LayerProjection.lift_pair b (CirclePacking21.Table.B:ℝ)
    (RadialAngular.actual x b i) (RadialAngular.actual x b j)
    (Real.cos (t j-t i)) (by linarith) hB hi.1 hj.1 (Real.cos_le_one _)
    (hsep i j hij)
  rw [hi.2,hj.2] at h
  unfold arc
  by_cases hji : j < i
  · simpa [hji,Real.cos_add_two_pi] using h
  · simpa [hji] using h

/-- A stronger geometric input is not needed: an actual canonical
polar configuration in the radial target already supplies the complete
localization hypothesis at the original radius b. -/
theorem target_framework (x : Fin 7 → ℝ)
    (hx : CirclePacking21.Global.InBox CirclePacking21.TablePilot.target x)
    (b : ℝ) (hb : 170092699/40000000 ≤ b) (hB : b ≤ (CirclePacking21.Table.B:ℝ))
    (t : Fin 20 → ℝ) (ht : t 0 = 0)
    (hangle : ∀ i j, i ≠ j → 0 ≤ arc t i j)
    (hsep : ∀ i j, i ≠ j → 4 ≤ CirclePacking21.Geometry.sqDist
      (RadialAngular.actual x b i) (RadialAngular.actual x b j)
      (Real.cos (t j-t i))) :
    ∃ z : Framework, LocalFeasible z ∧ z.b = b ∧
      ∃ r t' ra : Fin 20 → ℝ, Ordered r t' ∧
        (∀ i, (actualLo i : ℝ) ≤ ra i ∧ ra i ≤ (actualHi i : ℝ)) ∧
        (∀ i : Fin 19, z.center i =
          (ra (pos i)*Real.cos (t' (pos i)),ra (pos i)*Real.sin (t' (pos i)))) := by
  exact ⟨polarFramework x b t,framework_feasible x b t ht hsep,rfl,
    RadialAngular.lifted x,t,RadialAngular.actual x b,
    target_ordered_of_actual x hx b hb hB t ht hangle hsep,
    RadialAngular.actual_in x hx b hb hB,fun _ => rfl⟩

#print axioms framework_feasible
#print axioms target_ordered_of_actual
#print axioms target_framework

/-- The one remaining geometric obligation: every putatively smaller
packing, after the existence-preserving transformations, has a localized
framework. The lower cutoff is already strictly below the isolated root. -/
def GlobalLocalization : Prop :=
  ∀ R : ℝ, ∀ p : Fin 21 → Plane, IsPacking R p →
    (5252317475 : ℝ)/1000000000 ≤ R →
    R ≤ (52523174751 : ℝ)/10000000000 →
    ∃ z : Framework, LocalFeasible z ∧ z.b = R-1 ∧
      ∃ r t ra : Fin 20 → ℝ, Ordered r t ∧
        (∀ i, (actualLo i : ℝ) ≤ ra i ∧ ra i ≤ (actualHi i : ℝ)) ∧
        (∀ i : Fin 19, z.center i =
          (ra (pos i)*Real.cos (t (pos i)),ra (pos i)*Real.sin (t (pos i))))


/-- The precise radius-preserving output required of the global replay.
An existential feasible configuration at the enlarged radius B alone
does not imply this statement. -/
def ActualTargetCoverage : Prop :=
  ∀ R : ℝ, ∀ p : Fin 21 → Plane, IsPacking R p →
    (5252317475 : ℝ)/1000000000 ≤ R →
    R ≤ (52523174751 : ℝ)/10000000000 →
    ∃ x : Fin 7 → ℝ, CirclePacking21.Global.InBox CirclePacking21.TablePilot.target x ∧
      ∃ t : Fin 20 → ℝ, t 0 = 0 ∧
        (∀ i j, i ≠ j → 0 ≤ arc t i j) ∧
        (∀ i j, i ≠ j → 4 ≤ CirclePacking21.Geometry.sqDist
          (RadialAngular.actual x (R-1) i) (RadialAngular.actual x (R-1) j)
          (Real.cos (t j-t i)))

theorem global_of_actual_target (h : ActualTargetCoverage) : GlobalLocalization := by
  intro R p hp hlo hhi
  obtain ⟨x,hx,t,ht,ha,hs⟩ := h R p hp hlo hhi
  have hb : (170092699:ℝ)/40000000 ≤ R-1 := by linarith
  have hB : R-1 ≤ (CirclePacking21.Table.B:ℝ) := by
    norm_num [CirclePacking21.Table.B] 
    linarith
  simpa using target_framework x hx (R-1) hb hB t ht ha hs

#print axioms global_of_actual_target

theorem exact_optimum_of_global (hg : GlobalLocalization) :
    ∃ z : V, F z = 0 ∧
      IsPacking (1+z 36) (centers z) ∧ LowerBound 21 (1+z 36) ∧
      (5252317475 : ℝ)/1000000000 < 1+z 36 ∧
      1+z 36 < (52523174751 : ℝ)/10000000000 := by
  obtain ⟨z,hz,_⟩ := root_exists_unique
  obtain ⟨hl,hu⟩ := root_radius_interval z hz.1
  refine ⟨z,hz.2,exact_root_packing z hz.1 hz.2,?_,hl,hu⟩
  intro R p hp
  by_contra! hR
  let S := max R ((5252317475 : ℝ)/1000000000)
  have hS : S < 1+z 36 := max_lt hR hl
  obtain ⟨w,hw,hwb,r,t,ra,ht,hr,hxy⟩ :=
    hg S p (packing_mono hp (le_max_left _ _)) (le_max_right _ _) (hS.le.trans hu.le)
  have hx := localized_vector w r t ra hw ht hr hxy
  have hzc : ‖z-c‖ ≤ 1/10^18 := by
    simpa [Metric.mem_closedBall,dist_eq_norm] using hz.1
  have hfeas : LocalFeasible (decode (encode w)) := by
    rw [decode_encode w hw.anchor]
    exact hw
  have hm := LocalOptimality.local_minimum c z (encode w) M hz.2 hfeas hx
    (hzc.trans (by norm_num)) M_bound
    (by rw [← J_identified]; exact left_bound) radius_row_positive
  rw [encode_radius,hwb] at hm
  linarith

theorem exact_optimum_of_actual_target (h : ActualTargetCoverage) :
    ∃ z : V, F z = 0 ∧
      IsPacking (1+z 36) (centers z) ∧ LowerBound 21 (1+z 36) ∧
      (5252317475 : ℝ)/1000000000 < 1+z 36 ∧
      1+z 36 < (52523174751 : ℝ)/10000000000 :=
  exact_optimum_of_global (global_of_actual_target h)

#print axioms exact_optimum_of_global
#print axioms exact_optimum_of_actual_target

end CirclePacking21.Integration
