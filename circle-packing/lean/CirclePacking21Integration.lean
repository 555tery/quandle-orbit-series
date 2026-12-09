import CirclePacking21RootPacking
import CirclePacking21CartesianLocalization
import CirclePacking21LocalOptimality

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

#print axioms exact_optimum_of_global

end CirclePacking21.Integration
