import CirclePacking21
import CirclePacking21Root
import CirclePacking21MatrixBounds

/-! Coordinate form of the actual 37-variable contact framework and a
direct quadratic remainder estimate. No numerical differentiation. -/
namespace CirclePacking21.LocalVector

open CirclePacking21.MatrixBounds
open Matrix
open scoped BigOperators

abbrev V := Vec 37
abbrev A := Mat 37

def index (p : Fin 19) (a : Fin 2) : Nat :=
  if p.val = 7 then (if a.val = 0 then 36 else 37)
  else if p.val < 7 then 2*p.val+a.val else 14+2*(p.val-8)+a.val

def coord (x : V) (p : Fin 19) (a : Fin 2) : ℝ :=
  if h : index p a < 37 then x ⟨index p a,h⟩ else 0

def decode (x : V) : Framework :=
  ⟨fun p => (coord x p 0,coord x p 1), x 36⟩

theorem decode_anchor (x : V) : (decode x).center 7 = ((decode x).b,0) := by
  rfl

def F (x : V) : V := residual (decode x)

def L (x d : V) : V := linearizedResidual (decode x) (decode d)

theorem coord_sub (x y : V) (p : Fin 19) (a : Fin 2) :
    coord (x-y) p a = coord x p a - coord y p a := by
  unfold coord
  split <;> simp

theorem coord_abs_le (x : V) (p : Fin 19) (a : Fin 2) :
    |coord x p a| ≤ ‖x‖ := by
  unfold coord
  split
  · rw [← Real.norm_eq_abs]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).1 le_rfl _
  · simpa using norm_nonneg x

theorem coord_diff_le (x y : V) (p : Fin 19) (a : Fin 2) :
    |coord x p a - coord y p a| ≤ ‖x-y‖ := by
  rw [← coord_sub]
  exact coord_abs_le _ _ _

theorem b_diff_le (x y : V) : |x 36-y 36| ≤ ‖x-y‖ := by
  have h := (pi_norm_le_iff_of_nonneg (norm_nonneg (x-y))).1 le_rfl (36 : Fin 37)
  simpa [Real.norm_eq_abs] using h

/-- Scalar remainder about a fixed basepoint. Both endpoints may vary. -/
theorem scalar_remainder (u v c R D : ℝ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hu : |u-c| ≤ R) (hv : |v-c| ≤ R) (hd : |u-v| ≤ D) :
    |u^2-v^2-2*c*(u-v)| ≤ 2*R*D := by
  rw [show u^2-v^2-2*c*(u-v) = ((u-c)+(v-c))*(u-v) by ring, abs_mul]
  have hh := (abs_add_le (u-c) (v-c)).trans (add_le_add hu hv)
  calc
    |(u-c)+(v-c)| * |u-v| ≤ (R+R)*D :=
      mul_le_mul hh hd (abs_nonneg _) (by positivity)
    _ = 2*R*D := by ring

theorem contact_diff_le (u v : V) (p q : Fin 19) (a : Fin 2) :
    |(coord u p a-coord u q a)-(coord v p a-coord v q a)| ≤ 2*‖u-v‖ := by
  rw [show coord u p a-coord u q a-(coord v p a-coord v q a) =
    (coord u p a-coord v p a)-(coord u q a-coord v q a) by ring]
  have h := abs_sub_le (coord u p a-coord v p a) 0 (coord u q a-coord v q a)
  simp only [sub_zero,zero_sub,abs_neg] at h
  have h₁ := coord_diff_le u v p a
  have h₂ := coord_diff_le u v q a
  exact h.trans (by linarith)

theorem contact_remainder (u v c : V) (p q : Fin 19) (a : Fin 2)
    (rho : ℝ) (hrho : 0 ≤ rho) (hu : ‖u-c‖ ≤ rho) (hv : ‖v-c‖ ≤ rho) :
    |(coord u p a-coord u q a)^2-(coord v p a-coord v q a)^2-
      2*(coord c p a-coord c q a)*
        ((coord u p a-coord u q a)-(coord v p a-coord v q a))|
      ≤ 8*rho*‖u-v‖ := by
  have h := scalar_remainder (coord u p a-coord u q a)
    (coord v p a-coord v q a) (coord c p a-coord c q a)
    (2*rho) (2*‖u-v‖) (by positivity) (by positivity)
    ((contact_diff_le u c p q a).trans (by linarith))
    ((contact_diff_le v c p q a).trans (by linarith))
    (contact_diff_le u v p q a)
  convert h using 1 <;> ring

theorem coordinate_remainder (u v c : V) (p : Fin 19) (a : Fin 2)
    (rho : ℝ) (hrho : 0 ≤ rho) (hu : ‖u-c‖ ≤ rho) (hv : ‖v-c‖ ≤ rho) :
    |(coord u p a)^2-(coord v p a)^2-
      2*coord c p a*(coord u p a-coord v p a)| ≤ 2*rho*‖u-v‖ :=
  scalar_remainder _ _ _ _ _ hrho (norm_nonneg _)
    ((coord_diff_le u c p a).trans hu) ((coord_diff_le v c p a).trans hv)
    (coord_diff_le u v p a)

theorem radius_remainder (u v c : V) (rho : ℝ) (hrho : 0 ≤ rho)
    (hu : ‖u-c‖ ≤ rho) (hv : ‖v-c‖ ≤ rho) :
    |u 36^2-v 36^2-2*c 36*(u 36-v 36)| ≤ 2*rho*‖u-v‖ :=
  scalar_remainder _ _ _ _ _ hrho (norm_nonneg _)
    ((b_diff_le u c).trans hu) ((b_diff_le v c).trans hv) (b_diff_le u v)

/-- Uniform sup-norm quadratic remainder for all 37 actual equations. -/
theorem remainder (u v c : V) (rho : ℝ) (hrho : 0 ≤ rho)
    (hu : ‖u-c‖ ≤ rho) (hv : ‖v-c‖ ≤ rho) :
    ‖F u-F v-L c (u-v)‖ ≤ 16*rho*‖u-v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  rw [Real.norm_eq_abs]
  change |F u i-F v i-L c (u-v) i| ≤ _
  by_cases hi : i.val < 26
  · let p := (contacts ⟨i.val,hi⟩).1
    let q := (contacts ⟨i.val,hi⟩).2
    let e (a : Fin 2) := (coord u p a-coord u q a)^2-
      (coord v p a-coord v q a)^2-2*(coord c p a-coord c q a)*
        ((coord u p a-coord u q a)-(coord v p a-coord v q a))
    have he (a : Fin 2) : |e a| ≤ 8*rho*‖u-v‖ :=
      contact_remainder u v c p q a rho hrho hu hv
    have heq : F u i-F v i-L c (u-v) i = e 0+e 1 := by
      simp only [F,L,residual,linearizedResidual,dif_pos hi,gap,decode,coord_sub,e,p,q]
      ring
    rw [heq]
    exact (abs_add_le _ _).trans (by linarith [he 0,he 1])
  · let p := wallIndex i
    let e (a : Fin 2) := (coord u p a)^2-(coord v p a)^2-
      2*coord c p a*(coord u p a-coord v p a)
    let eB := u 36^2-v 36^2-2*c 36*(u 36-v 36)
    have he (a : Fin 2) : |e a| ≤ 2*rho*‖u-v‖ :=
      coordinate_remainder u v c p a rho hrho hu hv
    have hB : |eB| ≤ 2*rho*‖u-v‖ := radius_remainder u v c rho hrho hu hv
    have heq : F u i-F v i-L c (u-v) i = e 0+e 1-eB := by
      simp only [F,L,residual,linearizedResidual,dif_neg hi,normSq,decode,coord_sub,
        e,p,eB,Pi.sub_apply]
      ring
    rw [heq]
    have h := abs_sub_le (e 0+e 1) 0 eB
    simp only [sub_zero,zero_sub,abs_neg] at h
    have h' := abs_add_le (e 0) (e 1)
    have hn : 0 ≤ rho*‖u-v‖ := mul_nonneg hrho (norm_nonneg _)
    exact h.trans (by linarith [he 0,he 1])

/-- Direct contraction estimate from the center Jacobian, without a
separate continuity assumption on the Jacobian. -/
theorem newton_bound (M J : A) (c u v : V) (rho K eta : ℝ)
    (hrho : 0 ≤ rho) (hK : 0 ≤ K) (heta : 0 ≤ eta)
    (hu : ‖u-c‖ ≤ rho) (hv : ‖v-c‖ ≤ rho)
    (hJ : ∀ d, L c d = J *ᵥ d)
    (hM : ∀ i, (∑ j, |M i j|) ≤ K)
    (hE : ∀ i, (∑ j, |(1-M*J) i j|) ≤ eta) :
    ‖(u-M *ᵥ F u)-(v-M *ᵥ F v)‖ ≤ (eta+16*K*rho)*‖u-v‖ := by
  let e := F u-F v-J *ᵥ (u-v)
  have he : ‖e‖ ≤ 16*rho*‖u-v‖ := by
    simpa only [e,← hJ] using remainder u v c rho hrho hu hv
  have hm := row_norm_bound M e K hK hM
  have hlin := row_norm_bound (1-M*J) (u-v) eta heta hE
  have hid : (u-M *ᵥ F u)-(v-M *ᵥ F v) =
      (1-M*J) *ᵥ (u-v)-M *ᵥ e := by
    simp only [e,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_sub]
    abel
  rw [hid]
  have htri := norm_sub_le ((1-M*J) *ᵥ (u-v)) (M *ᵥ e)
  have hmul := mul_le_mul_of_nonneg_left he hK
  calc
    _ ≤ eta*‖u-v‖ + K*(16*rho*‖u-v‖) := by linarith
    _ = _ := by ring

#print axioms remainder
#print axioms newton_bound

end CirclePacking21.LocalVector
