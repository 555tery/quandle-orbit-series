import CirclePacking21RootPacking
import CirclePacking21CartesianLocalization
import CirclePacking21LocalOptimality
import CirclePacking21RadialAngular
import CirclePacking21LayerProjection
import CirclePacking21PolarOrder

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



/-! Radius-preserving refinement of the replay predicate. The ordinary
word feasibility is sufficient for all exclusions. The additional
actual witness is carried through the only nontrivial modification
of the radii, namely the origin move. -/
namespace ActualReplay

open CirclePacking21.Global CirclePacking21.ReplayRules
open CirclePacking21.NecessaryGeometry CirclePacking21.Geometry

noncomputable def radius {n m : ℕ} (N : ℕ) (b : ℝ)
    (x : Fin n → ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun i => CirclePacking21.CoarseTable.rad N (x i)) (fun _ => b)

/-- All original-radius pair constraints, with an explicit cyclic
layout. The angle witness includes every wall, not just the core. -/
def Witness {n m : ℕ} (N : ℕ) (b : ℝ)
    (e : (Fin n ⊕ Fin m) ≃ Fin (n+m)) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ CirclePacking21.CoarseTable.rad N (x i) ∧
    CirclePacking21.CoarseTable.rad N (x i) ≤ b) ∧
  ∃ t : Fin n ⊕ Fin m → ℝ,
    (∀ i j, e i ≤ e j → t i ≤ t j) ∧
    (∀ i j, t j-t i ≤ 2*Real.pi) ∧
    (∀ i j, i ≠ j → 4 ≤ sqDist (radius N b x i) (radius N b x j)
      (Real.cos (t j-t i)))

/-- The exact same angles and cyclic layout work after moving a core
disk to the origin, provided all other radii are at least two. -/
theorem witness_origin {n m N : ℕ} {b : ℝ}
    {e : (Fin n ⊕ Fin m) ≃ Fin (n+m)} {x : Fin n → ℝ}
    (h : Witness N b e x) (hb : 2 ≤ b) (i : Fin n)
    (hfar : ∀ j, j ≠ i → 2 ≤ CirclePacking21.CoarseTable.rad N (x j)) :
    Witness N b e (Function.update x i 0) := by
  obtain ⟨hr,t,hm,ht,hs⟩ := h
  let z : Fin n ⊕ Fin m := Sum.inl i
  have hz : radius N b (Function.update x i 0) z = 0 := by
    simp [radius,z,CirclePacking21.CoarseTable.rad]
  have he (a : Fin n ⊕ Fin m) (ha : a ≠ z) :
      radius N b (Function.update x i 0) a = radius N b x a := by
    cases a with
    | inl j =>
      have hj : j ≠ i := fun h => ha (by simp [z,h])
      simp [radius,Function.update_of_ne hj]
    | inr j => rfl
  have hf (a : Fin n ⊕ Fin m) (ha : a ≠ z) : 2 ≤ radius N b x a := by
    cases a with
    | inl j =>
      have hj : j ≠ i := fun h => ha (by simp [z,h])
      exact hfar j hj
    | inr j => exact hb
  refine ⟨?_,t,hm,ht,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simp [CirclePacking21.CoarseTable.rad,show 0 ≤ b by linarith]
    · simpa [Function.update_of_ne hj] using hr j
  · intro a d had
    by_cases ha : a = z
    · subst a
      rw [hz,he d (Ne.symm had)]
      exact CirclePacking21.OriginalPruning.zero_sep_left _ _ (hf d (Ne.symm had))
    · by_cases hd : d = z
      · subst d
        rw [he a ha,hz]
        exact CirclePacking21.OriginalPruning.zero_sep_right _ _ (hf a ha)
      · rw [he a ha,he d hd]
        exact hs a d had

def Feasible {n m : ℕ} (N : ℕ) (c : List ℕ) (b : ℝ)
    (e : (Fin n ⊕ Fin m) ≃ Fin (n+m)) (x : Fin n → ℝ) : Prop :=
  WordFeasible N c x ∧ Witness N b e x

/-- Refine the existing necessary-conditions interface without
changing any numerical check or certificate. -/
theorem necessary {n m N : ℕ} (c : List ℕ) (p : Params n) (b : ℝ)
    (e : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (h : Necessary p (WordFeasible N c))
    (hb : 2 ≤ b) (hN : 0 < N)
    (hround : 2 ≤ (p.pairMin:ℝ)*(CirclePacking21.Table.q/N)) :
    Necessary p (Feasible N c b e) := by
  constructor
  · intro x hx
    exact h.nonneg x hx.1
  · intro x hx
    exact h.triangle x hx.1
  · intro x hx
    exact h.prefixRadius x hx.1
  · intro x hx
    exact h.prefixMoment x hx.1
  · intro x hx i hi
    refine ⟨h.origin x hx.1 i hi,witness_origin hx.2 hb i ?_⟩
    intro j hj
    unfold CirclePacking21.CoarseTable.rad
    have hh := mul_le_mul_of_nonneg_right (hi j hj) (grid_step_pos N hN).le
    linarith
  · intro x hx
    exact h.angles x hx.1

/-- Apply an already checked stream to the stronger predicate. The
proof term hc is exactly the one used by the existing replay. -/
theorem chunk {n m N : ℕ} (c : List ℕ) (p : Params n) (b : ℝ)
    (e : (Fin n ⊕ Fin m) ≃ Fin (n+m))
    (h : Necessary p (WordFeasible N c))
    (hb : 2 ≤ b) (hN : 0 < N)
    (hround : 2 ≤ (p.pairMin:ℝ)*(CirclePacking21.Table.q/N))
    (es : List (CirclePacking21.Replay.Event n (Rule n)))
    (bs cs ts : List (Box n))
    (hc : CirclePacking21.Replay.runCover (check p) (originOK p) originTerminal
      (tightenOK p) es (bs,[]) = some (cs,ts))
    (hp : ∃ d ∈ bs, CirclePacking21.Replay.HasPoint (Feasible N c b e) d) :
    (∃ d ∈ cs, CirclePacking21.Replay.HasPoint (Feasible N c b e) d) ∨
    (∃ d ∈ ts, CirclePacking21.Replay.HasPoint (Feasible N c b e) d) := by
  apply stream_chunk_cover p (Feasible N c b e) _
    (necessary c p b e h hb hN hround) es bs cs ts hc
  · exact Or.inl
  · intro d hd hh
    exact Or.inr ⟨d,hd,hh⟩
  · exact hp

#print axioms witness_origin
#print axioms necessary
#print axioms chunk


/-- Finite combinatorial link after removing the origin: the remaining
twenty labels appear in the prescribed order, up to rotation/reflection.
The winding identity certifies this without comparing any real angles. -/
def fullPhase (f : Fin 20 → Fin 21) (rev : Bool) (i : Fin 20) : ℤ :=
  if rev then (if f 0 < f i then 1 else 0)
  else (if f i < f 0 then 1 else 0)

def fullWinding (f : Fin 20 → Fin 21) (rev : Bool) : Prop :=
  ∀ i j : Fin 20,
    fullPhase f rev j-fullPhase f rev i+(if j < i then (1:ℤ) else 0) =
      (if rev then (if f i < f j then 1 else 0)
       else (if f j < f i then 1 else 0))

instance (f : Fin 20 → Fin 21) (rev : Bool) : Decidable (fullWinding f rev) := by
  unfold fullWinding
  infer_instance

noncomputable def fullAngles (t : Fin 21 → ℝ) (f : Fin 20 → Fin 21)
    (rev : Bool) (i : Fin 20) : ℝ :=
  (if rev then -t (f i) else t (f i))+
    (fullPhase f rev i:ℝ)*(2*Real.pi)-
    (if rev then -t (f 0) else t (f 0))

theorem fullAngles_zero (t : Fin 21 → ℝ) (f : Fin 20 → Fin 21)
    (rev : Bool) : fullAngles t f rev 0 = 0 := by
  cases rev <;> simp [fullAngles,fullPhase]

theorem fullAngles_arc (t : Fin 21 → ℝ) (f : Fin 20 → Fin 21)
    (rev : Bool) (h : fullWinding f rev) (i j : Fin 20) :
    AngularLocalization.arc (fullAngles t f rev) i j =
      if rev then PruningGeometry.rarc t (f j) (f i) else PruningGeometry.rarc t (f i) (f j) := by
  have hw := h i j
  cases rev <;>
    by_cases hij : j < i <;>
    by_cases hab : f i < f j <;>
    by_cases hba : f j < f i <;>
    simp [hij,hab,hba] at hw <;>
    simp [fullAngles,AngularLocalization.arc,PruningGeometry.rarc,hij,hab,hba] <;>
    have hr := congrArg (fun z : ℤ => (z:ℝ)) hw <;>
    push_cast at hr <;>
    have hp := congrArg (fun z : ℝ => z*(2*Real.pi)) hr <;>
    nlinarith only [hp]

/-- Canonical fine-grid witness, retaining separation at b, not B. -/
def FineWitness (b : ℝ) (y : Fin 7 → ℝ) : Prop :=
  ∃ t : Fin 20 → ℝ, t 0 = 0 ∧
    (∀ i j, i ≠ j → 0 ≤ AngularLocalization.arc t i j) ∧
    (∀ i j, i ≠ j → 4 ≤ sqDist (RadialAngular.actual y b i)
      (RadialAngular.actual y b j) (Real.cos (t j-t i)))

/-- The full index map is generated from the gap word and the archive
link. Every core must agree with that link, and every other retained
label must be a wall. No geometric conclusion is a premise. -/
def fullLinkOK (e : (Fin 8 ⊕ Fin 13) ≃ Fin (8+13))
    (core : Fin 7 → Fin 8) (rev : Bool)
    (f : Fin 20 → Fin 21) : Prop :=
  Function.Injective f ∧ fullWinding f rev ∧
    ∀ i, (∀ j : Fin 7, RadialAngular.coreAt i = some j → f i = e (Sum.inl (core j))) ∧
      (RadialAngular.coreAt i = none → ∃ w : Fin 13, f i = e (Sum.inr w))

instance (e : (Fin 8 ⊕ Fin 13) ≃ Fin (8+13))
    (core : Fin 7 → Fin 8) (rev : Bool) (f : Fin 20 → Fin 21) :
    Decidable (fullLinkOK e core rev f) := by
  unfold fullLinkOK Function.Injective
  infer_instance

theorem fullLink_radius (b : ℝ) (x : Fin 8 → ℝ)
    (e : (Fin 8 ⊕ Fin 13) ≃ Fin (8+13))
    (core : Fin 7 → Fin 8) (rev : Bool) (f : Fin 20 → Fin 21)
    (h : fullLinkOK e core rev f) (i : Fin 20) :
    RadialAngular.actual (TerminalTransfer.projectedPoint x core) b i =
      radius 1024 b x (e.symm (f i)) := by
  have hi := h.2.2 i
  cases he : RadialAngular.coreAt i with
  | none =>
    obtain ⟨w,hw⟩ := hi.2 he
    simp [RadialAngular.actual,he,hw,radius]
  | some j =>
    have hj := hi.1 j he
    simp [RadialAngular.actual,he,hj,radius,TerminalTransfer.projected_radius]

/-- All twenty actual-radius pair inequalities survive deletion,
rotation and reflection. The source angular order is explicit;
the target winding identity is checked on finite integer indices. -/
theorem fullLink_witness (b : ℝ) (x : Fin 8 → ℝ)
    (e : (Fin 8 ⊕ Fin 13) ≃ Fin (8+13))
    (core : Fin 7 → Fin 8) (rev : Bool) (f : Fin 20 → Fin 21)
    (h : fullLinkOK e core rev f) (hw : Witness 1024 b e x) :
    FineWitness b (TerminalTransfer.projectedPoint x core) := by
  obtain ⟨_,t,hm,ht,hs⟩ := hw
  let u : Fin 21 → ℝ := fun i => t (e.symm i)
  have ha (i j : Fin 21) : 0 ≤ PruningGeometry.rarc u i j := by
    by_cases hij : j < i
    · simp only [PruningGeometry.rarc,hij,if_true]
      have hh := ht (e.symm j) (e.symm i)
      dsimp [u]
      linarith
    · simp only [PruningGeometry.rarc,hij,if_false,add_zero]
      apply sub_nonneg.mpr
      apply hm
      simpa using (le_of_not_gt hij)
  have hcos (i j : Fin 20) :
      Real.cos (fullAngles u f rev j-fullAngles u f rev i) =
        Real.cos (u (f j)-u (f i)) := by
    rw [← cos_arc (fullAngles u f rev) i j]
    change Real.cos (AngularLocalization.arc (fullAngles u f rev) i j) = _
    rw [fullAngles_arc u f rev h.2.1 i j]
    cases rev
    · exact cos_arc u (f i) (f j)
    · simp only [if_true]
      rw [cos_arc,show u (f i)-u (f j) = -(u (f j)-u (f i)) by ring,Real.cos_neg]
  refine ⟨fullAngles u f rev,fullAngles_zero u f rev,?_,?_⟩
  · intro i j _
    rw [fullAngles_arc u f rev h.2.1 i j]
    cases rev
    · exact ha (f i) (f j)
    · exact ha (f j) (f i)
  · intro i j hij
    rw [fullLink_radius b x e core rev f h i,
      fullLink_radius b x e core rev f h j,hcos]
    exact hs _ _ (fun he => hij (h.1 (e.symm.injective he)))

/-- The verified terminal link now provides both the fine radial root
and a witness at the original container radius. -/
theorem actual_terminal_transfer (p : Params 8) (roots : List (Box 7))
    (d : Box 8) (l : TerminalTransfer.Link roots) (x : Fin 8 → ℝ)
    (b : ℝ) (e : (Fin 8 ⊕ Fin 13) ≃ Fin (8+13))
    (f : Fin 20 → Fin 21)
    (hl : TerminalTransfer.linkOK p roots d l)
    (hf : fullLinkOK e l.core l.reversed f)
    (hx : InBox d x) (hw : Witness 1024 b e x) :
    ∃ y : Fin 7 → ℝ, InBox (roots.get l.target) y ∧ FineWitness b y :=
  ⟨TerminalTransfer.projectedPoint x l.core,
    (TerminalTransfer.link_sound p roots d l x hl hx).2.1,
    fullLink_witness b x e l.core l.reversed f hf hw⟩

#print axioms fullAngles_arc
#print axioms fullLink_witness
#print axioms actual_terminal_transfer


/-- The canonical rank of a core/wall label in a word of length eight
and sum thirteen. Modulo 21 is harmless for the checked words. -/
def wordRank (c : List ℕ) (a : Fin 8 ⊕ Fin 13) : Fin 21 :=
  ⟨(Sum.elim (fun i : Fin 8 => coreAt c i.val)
    (fun j : Fin 13 => (wallPositions c).getD j.val 0) a) % 21, Nat.mod_lt _ (by decide)⟩

def wordRankOK (c : List ℕ) : Prop :=
  Function.Bijective (wordRank c)

instance (c : List ℕ) : Decidable (wordRankOK c) := by
  unfold wordRankOK Function.Bijective Function.Injective Function.Surjective
  infer_instance

noncomputable def wordEquiv (c : List ℕ) (h : wordRankOK c) :
    (Fin 8 ⊕ Fin 13) ≃ Fin (8+13) :=
  Equiv.ofBijective (wordRank c) h

/-- Walk once from the first retained core (canonical position 17).
Skip the deleted origin and use the orientation encoded in the link. -/
def fullMap (c : List ℕ) (zero : Fin 8) (core : Fin 7 → Fin 8)
    (rev : Bool) (i : Fin 20) : Fin 21 :=
  let start := (wordRank c (Sum.inl (core 0))).val
  let z := (wordRank c (Sum.inl zero)).val
  let walk := ((List.range 21).map (fun k =>
    (if rev then start+21-k else start+k)%21)).filter (fun k => k != z)
  ⟨(walk.getD ((i.val+20-17)%20) 0)%21,Nat.mod_lt _ (by decide)⟩

/-- This predicate has only forward evaluations of wordRank, so
ordinary kernel decide can check it without evaluating a chosen inverse. -/
def wordFullLinkOK (c : List ℕ) (zero : Fin 8) (core : Fin 7 → Fin 8)
    (rev : Bool) : Prop :=
  let f := fullMap c zero core rev
  Function.Injective f ∧ fullWinding f rev ∧
    ∀ i, (∀ j : Fin 7, RadialAngular.coreAt i = some j → f i = wordRank c (Sum.inl (core j))) ∧
      (RadialAngular.coreAt i = none → ∃ w : Fin 13, f i = wordRank c (Sum.inr w))

instance (c : List ℕ) (zero : Fin 8) (core : Fin 7 → Fin 8) (rev : Bool) :
    Decidable (wordFullLinkOK c zero core rev) := by
  unfold wordFullLinkOK Function.Injective
  infer_instance

theorem wordFullLink_sound (c : List ℕ) (h : wordRankOK c)
    (zero : Fin 8) (core : Fin 7 → Fin 8) (rev : Bool)
    (hf : wordFullLinkOK c zero core rev) :
    fullLinkOK (wordEquiv c h) core rev (fullMap c zero core rev) := by
  exact hf

/-- Only the actual linked terminal need be used; retain list membership
in the original links_sound theorem to reuse the separately checked
finite layout of that link. -/
theorem linked_mem (p : Params 8) (roots : List (Box 7))
    (bs : List (Box 8)) (ls : List (TerminalTransfer.Link roots))
    (h : TerminalTransfer.linksOK p roots bs ls = true) (d : Box 8) (hd : d ∈ bs) :
    ∃ l ∈ ls, TerminalTransfer.linkOK p roots d l := by
  induction bs generalizing ls with
  | nil => simp at hd
  | cons a as ih =>
    cases ls with
    | nil => simp [TerminalTransfer.linksOK] at h
    | cons l ls =>
      have hh : decide (TerminalTransfer.linkOK p roots a l) = true ∧
          TerminalTransfer.linksOK p roots as ls = true := by
        simpa only [TerminalTransfer.linksOK,Bool.and_eq_true] using h
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨l,by simp,of_decide_eq_true hh.1⟩
      · obtain ⟨v,hv,hlink⟩ := ih ls hh.2 hd
        exact ⟨v,by simp [hv],hlink⟩

def wordLinksOK (c : List ℕ) {roots : List (Box 7)}
    (ls : List (TerminalTransfer.Link roots)) : Bool :=
  ls.all fun l => decide (wordFullLinkOK c l.zero l.core l.reversed)

theorem word_terminal_coverage (c : List ℕ) (hword : wordRankOK c)
    (p : Params 8) (roots : List (Box 7))
    (bs : List (Box 8)) (ls : List (TerminalTransfer.Link roots))
    (hlinks : TerminalTransfer.linksOK p roots bs ls = true)
    (hfull : wordLinksOK c ls = true)
    (d : Box 8) (hd : d ∈ bs) (x : Fin 8 → ℝ) (hx : InBox d x)
    (b : ℝ) (hw : Feasible 1024 c b (wordEquiv c hword) x)
    (hprofile : profileOK c p) :
    ∃ y : Fin 7 → ℝ, FineWitness b y ∧ Polar.Feasible y ∧ ∃ q ∈ roots, InBox q y := by
  obtain ⟨l,hl,hcert⟩ := linked_mem p roots bs ls hlinks d hd
  have hf : wordFullLinkOK c l.zero l.core l.reversed :=
    of_decide_eq_true (List.all_eq_true.mp hfull l hl)
  have hw' := fullLink_witness b x (wordEquiv c hword) l.core l.reversed
    (fullMap c l.zero l.core l.reversed)
    (wordFullLink_sound c hword l.zero l.core l.reversed hf) hw.2
  have hp := (word_feasible_iff 1024 c p hprofile x).mp hw.1
  exact ⟨TerminalTransfer.projectedPoint x l.core,hw',
    TerminalTransfer.projected_feasible p roots d l x hcert hp,
    roots.get l.target,List.get_mem _ _,(TerminalTransfer.link_sound p roots d l x hcert hx).2.1⟩

#print axioms wordFullLink_sound
#print axioms word_terminal_coverage


/-- Fine localization is pointwise: it restricts the same seven radii
without modifying them. Therefore the actual-radius witness survives
all fine subdivisions and exclusions unchanged. -/
theorem fine_to_framework (roots : List (Box 7))
    (hcover : ∀ d ∈ roots, CirclePacking21.Chunk.Covers Polar.Feasible
      TablePilot.target d)
    (b : ℝ) (hb : 170092699/40000000 ≤ b) (hB : b ≤ (Table.B:ℝ))
    (h : ∃ y : Fin 7 → ℝ, FineWitness b y ∧ Polar.Feasible y ∧
      ∃ d ∈ roots, InBox d y) :
    ∃ z : Framework, LocalFeasible z ∧ z.b = b ∧
      ∃ r t ra : Fin 20 → ℝ, Ordered r t ∧
        (∀ i, (actualLo i : ℝ) ≤ ra i ∧ ra i ≤ (actualHi i : ℝ)) ∧
        (∀ i : Fin 19, z.center i =
          (ra (pos i)*Real.cos (t (pos i)),ra (pos i)*Real.sin (t (pos i)))) := by
  obtain ⟨y,⟨t,ht,ha,hs⟩,hp,hr⟩ := h
  have hx : InBox TablePilot.target y :=
    CirclePacking21.Chunk.all_roots Polar.Feasible TablePilot.target roots hcover y hp hr
  exact target_framework y hx b hb hB t ht ha hs

#print axioms fine_to_framework


/-- Project the walls at the actual radius first, then lift those
same walls to B. Both packings have exactly the same sorted angles.
The core radii are identical in both representations. -/
theorem paired_layers (b : ℝ) (c : Fin 21 → Plane)
    (hb : 2 < b) (hB : b ≤ (Table.B:ℝ)) (hp : IsPacking (1+b) c) :
    ∃ a u t : Fin 21 → ℝ,
      Monotone t ∧ (∀ i, -Real.pi < t i ∧ t i ≤ Real.pi) ∧
      (∀ i, 0 ≤ a i ∧ a i ≤ b) ∧
      (∀ i, if u i = (Table.B:ℝ) then a i = b
        else a i = u i ∧ 0 ≤ u i ∧ u i ≤ (Table.q:ℝ)) ∧
      (∀ i j, i ≠ j → 4 ≤ sqDist (a i) (a j) (Real.cos (t j-t i))) ∧
      (∀ i j, i ≠ j → 4 ≤ sqDist (u i) (u j) (Real.cos (t j-t i))) := by
  obtain ⟨_,r,t,_,hr,hm,ht,hs⟩ := PolarOrder.sorted_polar b c (by linarith) hp
  obtain ⟨u,hu,hq,hsep⟩ := LayerProjection.lifted_polar b r t hb hB hr hs
  let a := fun i => LayerProjection.project b (r i)
  refine ⟨a,u,t,hm,ht,fun i => LayerProjection.project_bounds b _ (hr i),?_,?_,hsep⟩
  · intro i
    have h := hq i
    by_cases hi : LayerProjection.threshold b ≤ r i
    · have hui : u i = (Table.B:ℝ) := by simpa [hi] using h
      simp [hui,a,LayerProjection.project,hi]
    · have hh : u i = r i ∧ u i < (Table.q:ℝ) := by simpa [hi] using h
      have hqB : (Table.q:ℝ) < (Table.B:ℝ) := by norm_num [Table.q,Table.B]
      have hne : u i ≠ (Table.B:ℝ) := ne_of_lt (hh.2.trans hqB)
      rw [if_neg hne]
      exact ⟨by simp [a,LayerProjection.project,hi,hh.1],(hu i).1,hh.2.le⟩
  · intro i j hij
    exact LayerProjection.project_pair b _ _ _ hb (hr i) (hr j) (hs i j hij)

/-- The initial uncanonicalized cyclic word carries the full witness
at b, alongside the ordinary physical necessary predicate at B. Core
and wall ranks refer to the same sorted list of twenty-one centers. -/
theorem packing_actual_layers (b : ℝ) (c : Fin 21 → Plane)
    (hb : 2 < b) (hB : b ≤ (Table.B:ℝ)) (hp : IsPacking (1+b) c)
    (h14 : LowerBound 14 (1+(3312:ℝ)/1000)) :
    ∃ m k : ℕ, 8 ≤ m ∧ m ≤ 13 ∧ 8 ≤ k ∧ k ≤ 13 ∧ m+k = 21 ∧
      ∃ w ∈ Composition.words k m, ∃ r : Fin k → ℝ,
        (∀ i, 0 ≤ r i ∧ r i ≤ (Table.q:ℝ)) ∧ PhysicalWordFeasible w r ∧
        ∃ a t : Fin 21 → ℝ, ∃ core : Fin k → Fin 21, ∃ wall : Fin m → Fin 21,
          StrictMono core ∧ StrictMono wall ∧
          (∀ i j, core i ≠ wall j) ∧
          (∃ hk : 0 < k, w = List.ofFn (LayerCounts.gaps hk 21 (fun i => (core i).val))) ∧
          (∀ i, a (core i) = r i ∧ 0 ≤ r i ∧ r i ≤ b) ∧
          (∀ j, a (wall j) = b) ∧ Monotone t ∧
          (∀ i, -Real.pi < t i ∧ t i ≤ Real.pi) ∧
          (∀ i j, i ≠ j → 4 ≤ sqDist (a i) (a j) (Real.cos (t j-t i))) := by
  obtain ⟨a,u,t,hm,ht,ha,hrel,hactual,hlift⟩ := paired_layers b c hb hB hp
  let p := PolarOrder.unroll (by decide : 0 < 21) u t hm ht hlift
  have hfirst (i : Fin 21) : p.radius i.val = u i :=
    PolarOrder.extRadius_first (by decide) u i.val i.isLt
  have hcore (i : Fin 21) (hi : u i ≠ (Table.B:ℝ)) :
      a i = u i ∧ 0 ≤ u i ∧ u i ≤ (Table.q:ℝ) := by
    simpa [hi] using hrel i
  obtain ⟨s,hs,wall,hwl,hws,hw,core,hcl,hcs,hcn,hall⟩ :=
    LayerCounts.select_layers p
  have hwall := LayerCounts.wall_card p s (fun i hi => (hs i).mp hi)
  have hcores : (sᶜ : Finset (Fin 21)).card ≤ 13 := by
    apply LayerCounts.core_card u t _ _ hlift h14
    intro i hi
    have hne : u i ≠ (Table.B:ℝ) := by
      intro hh
      exact (Finset.mem_compl.mp hi) ((hs i).mpr ((hfirst i).trans hh))
    exact (hcore i hne).2
  obtain ⟨hm1,hm2,hk1,hk2,hmk⟩ := LayerCounts.profiles s hwall hcores
  let m := s.card
  let k := (sᶜ : Finset (Fin 21)).card
  have hk : 0 < k := by dsimp [k]; omega
  let r : Fin k → ℝ := fun i => p.radius (core i)
  let co : Fin k → Fin 21 := fun i => ⟨core i,hcl i⟩
  let wa : Fin m → Fin 21 := fun i => ⟨wall i,hwl i⟩
  have hrc (i : Fin k) : a (co i) = r i ∧ 0 ≤ r i ∧ r i ≤ (Table.q:ℝ) := by
    have he : r i = u (co i) := hfirst (co i)
    rw [he]
    exact hcore _ (fun hh => hcn i (he.trans hh))
  have haw (i : Fin m) : a (wa i) = b := by
    have he : u (wa i) = (Table.B:ℝ) := (hfirst (wa i)).symm.trans (hw i)
    simpa [he] using hrel (wa i)
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ (Table.q:ℝ) := fun i => (hrc i).2
  have hfull : ∀ i, (GeneralChains.arcWalls p (core i) (core i+21)).card = m :=
    fun i => LayerCounts.full_arc_count p s hs (core i) (hcl i) (hcn i)
  have hword := LayerCounts.gap_word hk 21 core hcl hcs
  have hkm : k+m = 21 := by dsimp [k,m]; omega
  rw [show 21-k = m by omega] at hword
  have hf := LayerCounts.physical_word_of_order hk (by dsimp [m]; omega) hkm
    p core wall hcl hcs hwl hws hw hr hall hfull
  refine ⟨m,k,hm1,hm2,hk1,hk2,by omega,_,hword,r,hr,hf,a,t,co,wa,?_,?_,?_,⟨hk,rfl⟩,?_,haw,hm,ht,hactual⟩
  · intro i j hij
    exact hcs hij
  · intro i j hij
    exact hws hij
  · intro i j he
    have hv : core i = wall j := congrArg (fun z : Fin 21 => z.val) he
    exact hcn i (by rw [hv,hw])
  · intro i
    exact ⟨(hrc i).1,(hr i).1,by rw [← (hrc i).1]; exact (ha (co i)).2⟩

#print axioms paired_layers
#print axioms packing_actual_layers


/-- A change of cyclic labels carries an actual packing at the same
radius. The winding identity is on ranks, independent of real angles.
This is the semantic part of canonicalization for every gap profile. -/
theorem witness_relabel {n m N : ℕ} {b : ℝ}
    {e e' : (Fin n ⊕ Fin m) ≃ Fin (n+m)}
    {x y : Fin n → ℝ}
    (f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m))
    (rev : Bool) (anchor : Fin (n+m))
    (h : Witness N b e x)
    (hr : ∀ i, 0 ≤ CoarseTable.rad N (y i) ∧ CoarseTable.rad N (y i) ≤ b)
    (hrad : ∀ i, radius N b y i = radius N b x (f i))
    (hwind : TerminalTransfer.wordWinding
      (fun i => e (f (e'.symm i))) anchor rev) :
    Witness N b e' y := by
  obtain ⟨_,t,hm,ht,hs⟩ := h
  let u : Fin (n+m) → ℝ := fun i => t (e.symm i)
  let g : Fin (n+m) → Fin (n+m) := fun i => e (f (e'.symm i))
  let v := TerminalTransfer.wordAngles u g anchor rev
  have ha (i j : Fin (n+m)) :
      0 ≤ PruningGeometry.rarc u i j ∧ PruningGeometry.rarc u i j ≤ 2*Real.pi := by
    by_cases hij : j < i
    · have hh := ht (e.symm j) (e.symm i)
      have hle := hm (e.symm j) (e.symm i) (by simpa using hij.le)
      simp only [PruningGeometry.rarc,hij,if_true]
      dsimp [u]
      constructor <;> linarith
    · have hle := hm (e.symm i) (e.symm j) (by simpa using le_of_not_gt hij)
      have hh := ht (e.symm i) (e.symm j)
      simp only [PruningGeometry.rarc,hij,if_false,add_zero]
      dsimp [u]
      constructor <;> linarith
  have hv (i j : Fin (n+m)) :
      0 ≤ PruningGeometry.rarc v i j ∧ PruningGeometry.rarc v i j ≤ 2*Real.pi := by
    rw [TerminalTransfer.wordAngles_arc u g anchor rev hwind i j]
    cases rev
    · exact ha (g i) (g j)
    · exact ha (g j) (g i)
  have hcos (i j : Fin (n+m)) :
      Real.cos (v j-v i) = Real.cos (u (g j)-u (g i)) := by
    rw [← cos_arc v i j]
    rw [TerminalTransfer.wordAngles_arc u g anchor rev hwind i j]
    cases rev
    · exact cos_arc u (g i) (g j)
    · simp only [if_true]
      rw [cos_arc,show u (g i)-u (g j) = -(u (g j)-u (g i)) by ring,Real.cos_neg]
  refine ⟨hr,fun i => v (e' i),?_,?_,?_⟩
  · intro i j hij
    have hh := (hv (e' i) (e' j)).1
    simp [PruningGeometry.rarc,not_lt_of_ge hij] at hh
    linarith
  · intro i j
    have hh := (hv (e' i) (e' j)).2
    by_cases hij : e' j < e' i
    · simp [PruningGeometry.rarc,hij] at hh
      linarith [Real.pi_pos]
    · simpa [PruningGeometry.rarc,hij] using hh
  · intro i j hij
    rw [hrad,hrad,hcos]
    simpa [u,g] using hs (f i) (f j) (fun he => hij (f.injective he))

#print axioms witness_relabel


/-- Prefix sums advance by precisely one gap, with the same indexing
convention as the archived layout. -/
theorem before_step (c : List ℕ) (i : ℕ) :
    ReplayRules.before c (i+1) = ReplayRules.before c i + c.getD i 0 := by
  induction c generalizing i with
  | nil => simp [ReplayRules.before]
  | cons a c ih =>
    cases i with
    | zero => simp [ReplayRules.before]
    | succ i =>
      change a + ReplayRules.before c (i+1) =
        (a + ReplayRules.before c i) + c.getD i 0
      rw [ih i]
      omega

/-- The core positions reconstructed from a gap word are the actual
core positions relative to the first core. This is a symbolic identity,
not a checked enumeration of layer partitions. -/
theorem core_rank_from_gaps {k L : ℕ} (hk : 0 < k)
    (co : Fin k → Fin L) (hm : StrictMono co)
    (i : Fin k) :
    ReplayRules.coreAt (List.ofFn (LayerCounts.gaps hk L (fun j => (co j).val))) i.val =
      (co i).val-(co ⟨0,hk⟩).val := by
  let w := List.ofFn (LayerCounts.gaps hk L (fun j => (co j).val))
  have h : ∀ j : ℕ, ∀ hj : j < k,
      ReplayRules.coreAt w j = (co ⟨j,hj⟩).val-(co ⟨0,hk⟩).val := by
    intro j
    induction j with
    | zero =>
      intro hj
      simp [ReplayRules.coreAt,ReplayRules.before]
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      have hp := ih hj'
      have hget : w.getD j 0 =
          LayerCounts.gaps hk L (fun z => (co z).val) ⟨j,hj'⟩ := by
        simp [w,List.getD,hj']
      have hgap : w.getD j 0 =
          (co ⟨j+1,hj⟩).val-(co ⟨j,hj'⟩).val-1 := by
        rw [hget]
        simp [LayerCounts.gaps,LayerCounts.nextCore,hj,hj']
      have hlt : (co ⟨j,hj'⟩).val < (co ⟨j+1,hj⟩).val :=
        hm (by change j < j+1; omega)
      have h0 : (co ⟨0,hk⟩).val ≤ (co ⟨j,hj'⟩).val :=
        hm.monotone (by change 0 ≤ j; omega)
      unfold ReplayRules.coreAt at hp ⊢
      rw [before_step,hgap]
      omega
  exact h i.val i.isLt

#print axioms core_rank_from_gaps


/-- A bijection of all physical ranks transports a packing into the
archived word convention. It is enough to identify the core labels:
the complement consists exactly of the thirteen walls. -/
theorem witness_of_rank_map (b : ℝ) (c : List ℕ)
    (hc : wordRankOK c) (N : ℕ) (hN : 0 < N)
    (r : Fin 8 → ℝ) (a t : Fin 21 → ℝ)
    (co : Fin 8 → Fin 21) (wa : Fin 13 → Fin 21)
    (he : Function.Surjective (Sum.elim co wa))
    (hr : ∀ i, a (co i) = r i ∧ 0 ≤ r i ∧ r i ≤ b)
    (hw : ∀ j, a (wa j) = b)
    (hm : Monotone t) (ht : ∀ i, -Real.pi < t i ∧ t i ≤ Real.pi)
    (hs : ∀ i j, i ≠ j → 4 ≤ sqDist (a i) (a j) (Real.cos (t j-t i)))
    (g : Fin 21 → Fin 21) (hg : Function.Injective g)
    (rev : Bool) (hwind : TerminalTransfer.wordWinding g 0 rev)
    (perm : Fin 8 → Fin 8) (hp : Function.Surjective perm)
    (hcore : ∀ i, g (wordRank c (Sum.inl i)) = co (perm i)) :
    Witness N b (wordEquiv c hc) (gridPoint N (fun i => r (perm i))) := by
  let e := wordEquiv c hc
  let v := TerminalTransfer.wordAngles t g 0 rev
  have ha (i j : Fin 21) :
      0 ≤ PruningGeometry.rarc t i j ∧ PruningGeometry.rarc t i j ≤ 2*Real.pi := by
    by_cases hij : j < i
    · have hh := hm hij.le
      have hi := (ht i).2
      have hj := (ht j).1
      simp only [PruningGeometry.rarc,hij,if_true]
      constructor <;> linarith
    · have hh := hm (le_of_not_gt hij)
      have hi := (ht i).1
      have hj := (ht j).2
      simp only [PruningGeometry.rarc,hij,if_false,add_zero]
      constructor <;> linarith
  have hv (i j : Fin 21) :
      0 ≤ PruningGeometry.rarc v i j ∧ PruningGeometry.rarc v i j ≤ 2*Real.pi := by
    rw [TerminalTransfer.wordAngles_arc t g 0 rev hwind i j]
    cases rev
    · exact ha (g i) (g j)
    · exact ha (g j) (g i)
  have hcos (i j : Fin 21) : Real.cos (v j-v i) = Real.cos (t (g j)-t (g i)) := by
    rw [← cos_arc v i j,TerminalTransfer.wordAngles_arc t g 0 rev hwind i j]
    cases rev
    · exact cos_arc t (g i) (g j)
    · simp only [if_true]
      rw [cos_arc,show t (g i)-t (g j) = -(t (g j)-t (g i)) by ring,Real.cos_neg]
  have hra (j : Fin 8 ⊕ Fin 13) :
      radius N b (gridPoint N (fun i => r (perm i))) j = a (g (e j)) := by
    cases j with
    | inl i =>
      change CoarseTable.rad N (gridPoint N (fun i => r (perm i)) i) =
        a (g (wordRank c (Sum.inl i)))
      rw [gridPoint_radius N hN,hcore]
      exact (hr (perm i)).1.symm
    | inr j =>
      change b = a (g (e (Sum.inr j)))
      obtain ⟨q,hq⟩ := he (g (e (Sum.inr j)))
      cases q with
      | inl i =>
        obtain ⟨i',hi'⟩ := hp i
        have hh : g (e (Sum.inl i')) = g (e (Sum.inr j)) := by
          change g (wordRank c (Sum.inl i')) = _
          rw [hcore,hi']
          exact hq
        have hh' := e.injective (hg hh)
        cases hh'
      | inr w =>
        change wa w = _ at hq
        rw [← hq,hw]
  refine ⟨?_,fun i => v (e i),?_,?_,?_⟩
  · intro i
    rw [gridPoint_radius N hN]
    exact (hr (perm i)).2
  · intro i j hij
    change e i ≤ e j at hij
    have hh := (hv (e i) (e j)).1
    simp [PruningGeometry.rarc,not_lt_of_ge hij] at hh
    linarith
  · intro i j
    have hh := (hv (e i) (e j)).2
    by_cases hij : e j < e i
    · simp [PruningGeometry.rarc,hij] at hh
      linarith [Real.pi_pos]
    · simpa [PruningGeometry.rarc,hij] using hh
  · intro i j hij
    rw [hra,hra,hcos]
    exact hs _ _ (fun hh => hij (e.injective (hg hh)))

/-- Distinct sorted core and wall ranks exhaust Fin 21 by cardinality.
No geometric or numerical search is involved. -/
theorem layer_rank_surjective (co : Fin 8 → Fin 21) (wa : Fin 13 → Fin 21)
    (hc : StrictMono co) (hw : StrictMono wa)
    (hdis : ∀ i j, co i ≠ wa j) : Function.Surjective (Sum.elim co wa) := by
  have hi : Function.Injective (Sum.elim co wa) := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hc.injective h)
      | inr j => exact False.elim (hdis i j h)
    | inr i =>
      cases j with
      | inl j => exact False.elim (hdis j i h.symm)
      | inr j => exact congrArg Sum.inr (hw.injective h)
  let E : Fin 8 ⊕ Fin 13 ≃ Fin 21 := finSumFinEquiv
  have hsur : Function.Surjective (fun i : Fin 21 => Sum.elim co wa (E.symm i)) :=
    Finite.surjective_of_injective (hi.comp E.symm.injective)
  intro y
  obtain ⟨i,hi'⟩ := hsur y
  exact ⟨E.symm i,hi'⟩

#print axioms witness_of_rank_map
#print axioms layer_rank_surjective


/-- Rank rotation/reflection on the fixed 21-position circle. -/
def rankRotation (start : Fin 21) (rev : Bool) (i : Fin 21) : Fin 21 :=
  ⟨(if rev then start.val+21-i.val else start.val+i.val)%21, Nat.mod_lt _ (by decide)⟩

/-- These are identities on labels only. No gap entries, radii or
geometric cases are enumerated by this check. -/
theorem rankRotation_checked :
    ∀ (start : Fin 21) (rev : Bool),
      Function.Injective (rankRotation start rev) ∧
      TerminalTransfer.wordWinding (rankRotation start rev) 0 rev := by
  unfold Function.Injective TerminalTransfer.wordWinding
  decide +kernel

theorem rankRotation_comp :
    ∀ (a s i : Fin 21) (rev : Bool),
      rankRotation a false (rankRotation s rev i) =
        rankRotation (rankRotation a false s) rev i := by
  decide +kernel

/-- The canonical word's core ranks are the actual core ranks after
rotating the cyclic cut to the first inner disk. -/
theorem rank_from_physical_word (co : Fin 8 → Fin 21) (hm : StrictMono co)
    (c : List ℕ)
    (hc : c = List.ofFn (LayerCounts.gaps (by decide : 0 < 8) 21
      (fun i => (co i).val))) (i : Fin 8) :
    rankRotation (co 0) false (wordRank c (Sum.inl i)) = co i := by
  have hh := core_rank_from_gaps (by decide : 0 < 8) co hm i
  have hp : coreAt c i.val = (co i).val-(co 0).val := by simpa [hc] using hh
  have hle : (co 0).val ≤ (co i).val := hm.monotone (Fin.zero_le i)
  have hl : (co i).val-(co 0).val < 21 := by have hi := (co i).isLt; omega
  apply Fin.ext
  simp [rankRotation,wordRank,hp,Nat.mod_eq_of_lt hl,Nat.add_sub_of_le hle,
    Nat.mod_eq_of_lt (co i).isLt]

/-- Per-word finite certificate of the core correspondence for a
rotation/reflection. It is checked only for a surviving canonical word
and its at most sixteen orbit representatives, not all packings. -/
def orbitRankOK (c d : List ℕ) (s : Fin 8) (rev : Bool) : Prop :=
  let perm := TerminalTransfer.dihedralCore s rev
  let start := wordRank c (Sum.inl (perm 0))
  ∀ i : Fin 8, rankRotation start rev (wordRank d (Sum.inl i)) =
    wordRank c (Sum.inl (perm i))

instance (c d : List ℕ) (s : Fin 8) (rev : Bool) :
    Decidable (orbitRankOK c d s rev) := by
  unfold orbitRankOK
  infer_instance

def survivorRanksOK (d : List ℕ) : Prop :=
  wordRankOK d ∧
  ∀ c ∈ Composition.orbitWords d, ∀ (s : Fin 8) (rev : Bool),
    d = (if rev then c.reverse else c).rotate s.val → orbitRankOK c d s rev

instance (d : List ℕ) : Decidable (survivorRanksOK d) := by
  unfold survivorRanksOK
  infer_instance

/-- Bridge from the physical gap word to an actual witness with the
canonical ranks used by the archived stream. The certificate only
supplies finite rank identities; all real geometry is proved above. -/
theorem witness_of_orbit (b : ℝ) (c d : List ℕ)
    (hd : wordRankOK d) (N : ℕ) (hN : 0 < N)
    (r : Fin 8 → ℝ) (a t : Fin 21 → ℝ)
    (co : Fin 8 → Fin 21) (wa : Fin 13 → Fin 21)
    (hc : StrictMono co) (hw : StrictMono wa) (hdis : ∀ i j, co i ≠ wa j)
    (hcword : c = List.ofFn (LayerCounts.gaps (by decide : 0 < 8) 21
      (fun i => (co i).val)))
    (hr : ∀ i, a (co i) = r i ∧ 0 ≤ r i ∧ r i ≤ b)
    (hwa : ∀ j, a (wa j) = b)
    (hm : Monotone t) (ht : ∀ i, -Real.pi < t i ∧ t i ≤ Real.pi)
    (hs : ∀ i j, i ≠ j → 4 ≤ sqDist (a i) (a j) (Real.cos (t j-t i)))
    (s : Fin 8) (rev : Bool) (h : orbitRankOK c d s rev) :
    Witness N b (wordEquiv d hd)
      (gridPoint N (fun i => r (TerminalTransfer.dihedralCore s rev i))) := by
  let perm := TerminalTransfer.dihedralCore s rev
  let start := wordRank c (Sum.inl (perm 0))
  let g := rankRotation (rankRotation (co 0) false start) rev
  have hp : Function.Surjective perm := by
    have hi := (TerminalTransfer.dihedralIndex_checked 8 (by decide) 0 s rev rfl).1
    exact Finite.surjective_of_injective hi
  apply witness_of_rank_map b d hd N hN r a t co wa
    (layer_rank_surjective co wa hc hw hdis) hr hwa hm ht hs
    g (rankRotation_checked _ _).1 rev (rankRotation_checked _ _).2 perm hp
  intro i
  change rankRotation (rankRotation (co 0) false start) rev
    (wordRank d (Sum.inl i)) = co (perm i)
  rw [← rankRotation_comp (co 0) start _ rev]
  have hh : rankRotation start rev (wordRank d (Sum.inl i)) =
      wordRank c (Sum.inl (perm i)) := h i
  rw [hh]
  exact rank_from_physical_word co hc c hcword (perm i)

#print axioms rankRotation_checked
#print axioms rank_from_physical_word
#print axioms witness_of_orbit


/-- Every orbit representative has the original word in its own
orbit, including the reflection case. -/
theorem orbit_symmetric {c d : List ℕ} (hc : 0 < c.length)
    (h : d ∈ Composition.orbitWords c) : c ∈ Composition.orbitWords d := by
  have hd : 0 < d.length := by rw [(Composition.orbit_perm hc h).length_eq]; exact hc
  apply (Composition.mem_orbitWords hd).mpr
  rcases (Composition.mem_orbitWords hc).mp h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using h.symm.reverse)

/-- Global initial coverage with the stronger original-radius predicate.
All exclusions remain those of the original physical certificate.
Only surviving words need the extra, finite rank checks. -/
theorem packing_actual_surviving_word (b : ℝ) (c : Fin 21 → Plane)
    (hb : 2 < b) (hB : b ≤ (Table.B:ℝ)) (hp : IsPacking (1+b) c)
    (h14 : LowerBound 14 (1+(3312:ℝ)/1000))
    (survivors : List (List ℕ))
    (hex : ∀ m k : ℕ, 8 ≤ m → m ≤ 13 → 8 ≤ k → k ≤ 13 → m+k = 21 →
      ∀ w ∈ Composition.canonicalWords k m,
        (m ≠ 13 ∨ w ∉ survivors) → PhysicalExclusion k w)
    (hcert : ∀ d ∈ survivors, survivorRanksOK d) :
    ∃ d ∈ survivors, ∃ hd : wordRankOK d, ∃ x : Fin 8 → ℝ,
      InBox (initialBox 8 1024) x ∧ Feasible 1024 d b (wordEquiv d hd) x := by
  obtain ⟨m,k,hm1,hm2,hk1,hk2,hmk,w,hw,r,hr,hphys,a,t,co,wa,hco,hwa,
    hdis,⟨hk,hgap⟩,hra,haw,htmono,htrange,hsep⟩ :=
    packing_actual_layers b c hb hB hp h14
  obtain ⟨d,hd,horbit⟩ := Composition.canonicalWords_complete hk hw
  have hlen := (Composition.mem_words.mp hw).1
  have hlen' : d.length = k :=
    (Composition.orbit_perm (by omega : 0 < w.length) horbit).length_eq.trans hlen
  have hsum : w.sum = d.sum :=
    (Composition.orbit_perm (by omega : 0 < w.length) horbit).sum_eq.symm
  obtain ⟨s,rev,hdrot⟩ : ∃ s : Fin k, ∃ rev : Bool,
      d = (if rev then w.reverse else w).rotate s.val := by
    rcases (Composition.mem_orbitWords (by omega : 0 < w.length)).mp horbit with h | h
    · obtain ⟨j,hj⟩ := h
      let s : Fin k := ⟨j%k,Nat.mod_lt _ hk⟩
      refine ⟨s,false,?_⟩
      change d = w.rotate (j%k)
      rw [← hlen,List.rotate_mod,hj]
    · obtain ⟨j,hj⟩ := h
      let s : Fin k := ⟨j%k,Nat.mod_lt _ hk⟩
      refine ⟨s,true,?_⟩
      change d = w.reverse.rotate (j%k)
      have hl : w.reverse.length = k := by simp [hlen]
      rw [← hl,List.rotate_mod,hj]
  let perm := TerminalTransfer.dihedralCore s rev
  obtain ⟨hinj,hwinding,hindices⟩ :=
    TerminalTransfer.dihedralIndex_checked k ⟨hk1,hk2⟩ (⟨0,hk⟩ : Fin k) s rev rfl
  have hcount (i j : Fin k) :
      cyclicCount d i.val j.val =
        if rev then cyclicCount w (perm j).val (perm i).val
        else cyclicCount w (perm i).val (perm j).val := by
    apply TerminalTransfer.cyclicCount_relabel s rev w d hlen hlen' _ hindices
    intro l hl
    rw [hdrot]
    exact TerminalTransfer.dihedral_entries s rev w hlen l hl
  let u : Fin k → ℝ := fun i => r (perm i)
  have hu : ∀ i, 0 ≤ u i ∧ u i ≤ (Table.q:ℝ) := fun i => hr (perm i)
  have hf : PhysicalWordFeasible d u := by
    obtain ⟨tt,htt⟩ := hphys
    change WordFeasible 1 d (gridPoint 1 u)
    unfold WordFeasible
    rw [← hsum]
    exact ⟨TerminalTransfer.wordAngles tt perm ⟨0,hk⟩ rev,
      TerminalTransfer.angular_relabel _ _ perm ⟨0,hk⟩ rev hinj hwinding hcount _ tt htt⟩
  have hm : m = 13 := by
    by_contra h
    exact hex m k hm1 hm2 hk1 hk2 hmk d hd (Or.inl h) u hu hf
  have hmem : d ∈ survivors := by
    by_contra h
    exact hex m k hm1 hm2 hk1 hk2 hmk d hd (Or.inr h) u hu hf
  have hk8 : k = 8 := by omega
  cases hm
  cases hk8
  have hcd : w ∈ Composition.orbitWords d := orbit_symmetric (by omega) horbit
  have hcert' := hcert d hmem
  refine ⟨d,hmem,hcert'.1,gridPoint 1024 u,gridPoint_in 1024 (by decide) u hu,?_⟩
  refine ⟨(word_grid_iff 1024 (by decide) d u).mpr hf,?_⟩
  exact witness_of_orbit b w d hcert'.1 1024 (by decide) r a t co wa hco hwa hdis
    hgap hra haw htmono htrange hsep s rev (hcert'.2 w hcd s rev hdrot)

#print axioms packing_actual_surviving_word


/-- The seven canonical words are the possible splits of a gap of
(1,2,2,2,2,2,2) by insertion of the deleted origin. Their coverage is
NOT inferred from this list: the original exclusions and cover proofs
remain explicit inputs to exact_optimum_of_certificates. -/
def survivors21 : List (List ℕ) :=
  [[0,1,2,2,2,2,2,2],
   [0,2,1,2,2,2,2,2],
   [0,2,2,1,2,2,2,2],
   [0,2,2,2,1,2,2,2],
   [1,1,1,2,2,2,2,2],
   [1,1,2,1,2,2,2,2],
   [1,1,2,2,1,2,2,2]]

theorem survivors21_ranks (d : List ℕ) (hd : d ∈ survivors21) :
    survivorRanksOK d := by
  simp only [survivors21,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem survivors21_canonical (d : List ℕ) (hd : d ∈ survivors21) :
    d ∈ Composition.canonicalWords 8 13 := by
  apply Composition.mem_canonicalWords.mpr
  simp only [survivors21,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

#print axioms survivors21_ranks
#print axioms survivors21_canonical

end ActualReplay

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


/-- The final assembly consumes three independent families of checked
certificates: exclusions, surviving-class coverage, and fine coverage.
The remaining small-packing lower bound is explicit. -/
theorem exact_optimum_of_certificates
    (h14 : LowerBound 14 (1+(3312:ℝ)/1000))
    (survivors : List (List ℕ)) (roots : List (CirclePacking21.Global.Box 7))
    (hex : ∀ m k : ℕ, 8 ≤ m → m ≤ 13 → 8 ≤ k → k ≤ 13 → m+k = 21 →
      ∀ w ∈ Composition.canonicalWords k m,
        (m ≠ 13 ∨ w ∉ survivors) → NecessaryGeometry.PhysicalExclusion k w)
    (hranks : ∀ d ∈ survivors, ActualReplay.survivorRanksOK d)
    (hcover : ∀ d ∈ survivors, ∀ hd : ActualReplay.wordRankOK d,
      ∀ b : ℝ, 2 ≤ b → ∀ x : Fin 8 → ℝ,
      CirclePacking21.Global.InBox (NecessaryGeometry.initialBox 8 1024) x →
      ActualReplay.Feasible 1024 d b (ActualReplay.wordEquiv d hd) x →
      ∃ y : Fin 7 → ℝ, ActualReplay.FineWitness b y ∧ Polar.Feasible y ∧
        ∃ q ∈ roots, CirclePacking21.Global.InBox q y)
    (hfine : ∀ q ∈ roots, CirclePacking21.Chunk.Covers Polar.Feasible TablePilot.target q) :
    ∃ z : V, F z = 0 ∧
      IsPacking (1+z 36) (centers z) ∧ LowerBound 21 (1+z 36) ∧
      (5252317475 : ℝ)/1000000000 < 1+z 36 ∧
      1+z 36 < (52523174751 : ℝ)/10000000000 := by
  apply exact_optimum_of_global
  intro R p hp hlo hhi
  let b := R-1
  have hb : 2 < b := by dsimp [b]; linarith
  have hb0 : (170092699:ℝ)/40000000 ≤ b := by dsimp [b]; linarith
  have hB : b ≤ (Table.B:ℝ) := by
    norm_num [Table.B,b]
    linarith
  have hp' : IsPacking (1+b) p := by
    have he : 1+b = R := by dsimp [b]; ring
    rwa [he]
  obtain ⟨d,hd,hr,x,hx,hp''⟩ :=
    ActualReplay.packing_actual_surviving_word b p hb hB hp' h14 survivors hex hranks
  exact ActualReplay.fine_to_framework roots hfine b hb0 hB
    (hcover d hd hr b hb.le x hx hp'')

#print axioms exact_optimum_of_certificates

end CirclePacking21.Integration
