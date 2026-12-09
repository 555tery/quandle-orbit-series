import Mathlib

/-!
An application of Mathlib's Banach fixed-point theorem to the local
rational Newton certificate. This separates the analytical argument from
the outstanding concrete matrix-norm and polynomial bounds.
-/
namespace CirclePacking21.Root

open Set Function Metric

/-- A contracting map with a center-displacement bound maps a closed
ball into itself and has precisely one fixed point there. -/
theorem closedBall_fixedPoint {V : Type*} [MetricSpace V] [CompleteSpace V]
    (T : V → V) (x : V) (rho delta : ℝ) (K : NNReal)
    (hrho : 0 ≤ rho) (hK : K < 1)
    (hmove : dist (T x) x ≤ delta)
    (hmargin : delta + (K : ℝ) * rho ≤ rho)
    (hlip : ∀ u v, u ∈ closedBall x rho → v ∈ closedBall x rho →
      dist (T u) (T v) ≤ (K : ℝ) * dist u v) :
    ∃! z, z ∈ closedBall x rho ∧ T z = z := by
  have hx : x ∈ closedBall x rho := by
    simpa [Metric.mem_closedBall] using hrho
  have hmaps : MapsTo T (closedBall x rho) (closedBall x rho) := by
    intro u hu
    have h1 := hlip u x hu hx
    have h2 := dist_triangle (T u) (T x) x
    have hu' := Metric.mem_closedBall.mp hu
    have h3 := mul_le_mul_of_nonneg_left hu' (show 0 ≤ (K : ℝ) by positivity)
    apply Metric.mem_closedBall.mpr
    linarith
  have hcontract : ContractingWith K (hmaps.restrict T _ _) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    exact hlip u.val v.val u.property v.property
  obtain ⟨z, hz, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      hmaps hcontract hx (edist_ne_top x (T x))
  refine ⟨z, ⟨hz, hfix⟩, ?_⟩
  intro y hy
  have hd := hlip y z hy.1 hz
  rw [hy.2, hfix.eq] at hd
  have hcast : (K : ℝ) < 1 := by exact_mod_cast hK
  by_contra hne
  have hpos := dist_pos.mpr hne
  have hmul := mul_pos (sub_pos.mpr hcast) hpos
  nlinarith

/-- Root existence and uniqueness for a preconditioned Newton map,
given proved local Lipschitz and center displacement bounds and an
injective-at-zero preconditioner. -/
theorem root_of_contraction {V W : Type*} [NormedAddCommGroup V]
    [CompleteSpace V] [Zero W]
    (F : V → W) (M : W → V) (x : V) (rho delta : ℝ) (K : NNReal)
    (hM : ∀ w, M w = 0 ↔ w = 0)
    (hrho : 0 ≤ rho) (hK : K < 1)
    (hmove : dist (x - M (F x)) x ≤ delta)
    (hmargin : delta + (K : ℝ) * rho ≤ rho)
    (hlip : ∀ u v, u ∈ closedBall x rho → v ∈ closedBall x rho →
      dist (u - M (F u)) (v - M (F v)) ≤ (K : ℝ) * dist u v) :
    ∃! z, z ∈ closedBall x rho ∧ F z = 0 := by
  obtain ⟨z, hz, hu⟩ :=
    closedBall_fixedPoint (V := V) (fun v => v - M (F v)) x rho delta K
      hrho hK hmove hmargin hlip
  have hroot : F z = 0 := (hM _).mp (sub_eq_self.mp hz.2)
  refine ⟨z, ⟨hz.1, hroot⟩, ?_⟩
  intro y hy
  apply hu y
  exact ⟨hy.1, sub_eq_self.mpr ((hM _).mpr hy.2)⟩

end CirclePacking21.Root
