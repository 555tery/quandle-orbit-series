import CirclePacking21Polar

/-! Derive the wall-chain predicate from a full cyclically ordered
20-point polar configuration with canonical gap word (1,2,2,2,2,2,2).
The order is unrolled through two revolutions, so no circular arithmetic
is needed in the telescoping argument. -/
namespace CirclePacking21.OrderedChains

open CirclePacking21.Polar CirclePacking21.Table CirclePacking21.Geometry
open scoped BigOperators
set_option maxHeartbeats 0

def core (i : Fin 7) : ℕ := (![0,2,5,8,11,14,17] : Fin 7 → ℕ) i
def start (i : Fin 7) : ℕ := (before i).toNat
def last (i j : Fin 7) : ℕ := start i + nSteps i j
def finish (i j : Fin 7) : ℕ := core j + (if j < i then 20 else 0)
def wall (k : ℕ) : ℕ :=
  (![1,3,4,6,7,9,10,12,13,15,16,18,19,
     21,23,24,26,27,29,30,32,33,35,36,38,39] : Fin 26 → ℕ)
    ⟨k%26, Nat.mod_lt _ (by decide)⟩

theorem wall_bound (k : ℕ) (h : k < 26) : wall k < 40 := by
  interval_cases k <;> decide

theorem wall_next (k : ℕ) (h : k+1 < 26) : wall k < wall (k+1) := by
  have hk : k < 25 := by omega
  interval_cases k <;> decide

theorem wall_mono (a b : ℕ) (hab : a ≤ b) (hb : b < 26) : wall a ≤ wall b := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases he : a = b+1
    · subst a
      exact le_rfl
    · have hle : a ≤ b := by omega
      exact (ih a hle (by omega)).trans (wall_next b hb).le

theorem indices (i j : Fin 7) (h : i ≠ j) :
    core i < wall (start i) ∧
    wall (last i j) < finish i j ∧
    finish i j < core i+20 ∧
    finish i j < 40 ∧ last i j < 26 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- Telescoping of the differences between consecutive wall angles. -/
theorem sum_diffs (f : ℕ → ℝ) (n : ℕ) :
    (∑ k : Fin n, (f (k.val+1)-f k.val)) = f n-f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ k : Fin n, (f (k.val+1)-f k.val))+
      (f (n+1)-f n) = f (n+1)-f 0
    rw [ih]
    ring

/-- Only full ordered pair separations, wall radii, and periodicity are
required; no wall-chain inequalities are included in this interface. -/
structure Unrolled (x : Fin 7 → ℝ) where
  theta : ℕ → ℝ
  radius : ℕ → ℝ
  mono : Monotone theta
  theta_period : ∀ k : ℕ, k < 20 → theta (k+20) = theta k+2*Real.pi
  radius_period : ∀ k : ℕ, k < 20 → radius (k+20) = radius k
  core_radius : ∀ i, radius (core i) = rad (x i)
  wall_radius : ∀ k, k < 26 → radius (wall k) = (B : ℝ)
  separated : ∀ a b : ℕ, a < b → b < a+20 → b < 40 →
    4 ≤ sqDist (radius a) (radius b) (Real.cos (theta b-theta a))

theorem core_bound (i : Fin 7) : core i < 20 := by fin_cases i <;> decide

theorem finish_angle (x : Fin 7 → ℝ) (p : Unrolled x) (i j : Fin 7) :
    p.theta (finish i j)-p.theta (core i) =
      arc (fun k => p.theta (core k)) i j := by
  by_cases h : j < i
  · simp only [finish,if_pos h,arc]
    rw [p.theta_period _ (core_bound j)]
    ring
  · simp [finish,arc,h]

theorem finish_radius (x : Fin 7 → ℝ) (p : Unrolled x) (i j : Fin 7) :
    p.radius (finish i j) = rad (x j) := by
  by_cases h : j < i
  · simp only [finish,if_pos h]
    rw [p.radius_period _ (core_bound j),p.core_radius]
  · simp [finish,h,p.core_radius]

theorem start_le_last (i j : Fin 7) : start i ≤ last i j := by
  unfold last
  omega

theorem wall_chain (x : Fin 7 → ℝ) (p : Unrolled x) (i j : Fin 7) (h : i ≠ j) :
    Nonempty (WallChain (rad (x i)) (rad (x j))
      (arc (fun k => p.theta (core k)) i j) (nSteps i j)) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := indices i j h
  have hs := start_le_last i j
  have hfirst : wall (start i) ≤ wall (last i j) := wall_mono _ _ hs he
  have hcore : core i < finish i j := by omega
  have hstart : start i < 26 := by omega
  let first := p.theta (wall (start i))-p.theta (core i)
  let tail := p.theta (finish i j)-p.theta (wall (last i j))
  let mid (k : Fin (nSteps i j)) :=
    p.theta (wall (start i+k.val+1))-p.theta (wall (start i+k.val))
  refine ⟨⟨first,tail,mid,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact sub_nonneg.mpr (p.mono ha.le)
  · exact sub_nonneg.mpr (p.mono hb.le)
  · intro k
    have hkle : start i+k.val+1 ≤ last i j := by
      unfold last
      have hh := k.isLt
      omega
    exact sub_nonneg.mpr (p.mono (wall_next _ (by omega)).le)
  · have hsep := p.separated (core i) (wall (start i)) ha
      (by omega) (by omega)
    rw [p.core_radius,p.wall_radius _ hstart] at hsep
    exact hsep
  · have hsep := p.separated (wall (last i j)) (finish i j) hb
      (by omega) hd
    rw [p.wall_radius _ he,finish_radius] at hsep
    unfold sqDist at hsep ⊢
    dsimp [tail]
    nlinarith only [hsep]
  · intro k
    have hkle : start i+k.val+1 ≤ last i j := by
      unfold last
      have hh := k.isLt
      omega
    have hkn : start i+k.val+1 < 26 := by omega
    have h0 := wall_mono (start i) (start i+k.val) (by omega) (by omega)
    have h1 := wall_mono (start i+k.val+1) (last i j) hkle he
    have hsep := p.separated (wall (start i+k.val)) (wall (start i+k.val+1))
      (wall_next _ hkn) (by omega) (by omega)
    rw [p.wall_radius _ (by omega),p.wall_radius _ hkn] at hsep
    exact hsep
  · have ht := sum_diffs (fun k => p.theta (wall (start i+k))) (nSteps i j)
    change (∑ k : Fin (nSteps i j), mid k) =
      p.theta (wall (last i j))-p.theta (wall (start i)) at ht
    rw [ht,← finish_angle x p i j]
    dsimp [first,tail]
    linarith

theorem feasible (x : Fin 7 → ℝ) (p : Unrolled x)
    (hr : ∀ i, 0 ≤ x i ∧ rad (x i)^2 ≤ (B : ℝ)^2-4) :
    Feasible x := by
  refine ⟨hr,fun k => p.theta (core k),?_⟩
  intro i j hij
  obtain ⟨ha,hb,hc,hd,he⟩ := indices i j hij
  have hf := wall_mono (start i) (last i j) (start_le_last i j) he
  have hlt : core i < finish i j := by omega
  refine ⟨?_,?_,wall_chain x p i j hij⟩
  · rw [← finish_angle x p i j]
    exact sub_nonneg.mpr (p.mono hlt.le)
  · have hs := p.separated (core i) (finish i j) hlt hc hd
    rw [p.core_radius,finish_radius,finish_angle] at hs
    exact hs

#print axioms feasible

/-- The usual single-revolution ordered representation; only its first
20 entries matter. The span condition is the ordinary circular order. -/
structure FiniteOrder (x : Fin 7 → ℝ) where
  theta : ℕ → ℝ
  radius : ℕ → ℝ
  sorted : ∀ a b : ℕ, a ≤ b → b < 20 → theta a ≤ theta b
  span : theta 19 ≤ theta 0 + 2*Real.pi
  core_radius : ∀ i, radius (core i) = rad (x i)
  wall_radius : ∀ k, k < 13 → radius (wall k) = (B : ℝ)
  separated : ∀ a b : ℕ, a < 20 → b < 20 → a ≠ b →
    4 ≤ sqDist (radius a) (radius b) (Real.cos (theta b-theta a))

noncomputable def extTheta (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < 20 then t k
  else if k < 40 then t (k-20)+2*Real.pi
  else t 19+2*Real.pi

def extRadius (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < 20 then r k else r (k-20)

theorem ext_first (t : ℕ → ℝ) (k : ℕ) (hk : k < 20) :
    extTheta t k = t k := by simp [extTheta,hk]

theorem ext_second (t : ℕ → ℝ) (k : ℕ) (hk : 20 ≤ k) (hk' : k < 40) :
    extTheta t k = t (k-20)+2*Real.pi := by
  simp [extTheta,not_lt.mpr hk,hk']

theorem ext_mono (t : ℕ → ℝ)
    (hs : ∀ a b : ℕ, a ≤ b → b < 20 → t a ≤ t b)
    (hspan : t 19 ≤ t 0 + 2*Real.pi) : Monotone (extTheta t) := by
  intro a b hab
  by_cases hb : b < 20
  · rw [ext_first _ _ (by omega),ext_first _ _ hb]
    exact hs a b hab hb
  · by_cases ha : a < 20
    · rw [ext_first _ _ ha]
      have h₁ := hs a 19 (by omega) (by decide)
      by_cases hb' : b < 40
      · rw [ext_second _ _ (by omega) hb']
        have h₂ := hs 0 (b-20) (by omega) (by omega)
        linarith
      · simp only [extTheta,if_neg hb,if_neg hb']
        linarith [Real.pi_pos]
    · by_cases hb' : b < 40
      · rw [ext_second _ _ (by omega) (by omega),ext_second _ _ (by omega) hb']
        have hh := hs (a-20) (b-20) (by omega) (by omega)
        linarith
      · by_cases ha' : a < 40
        · rw [ext_second _ _ (by omega) ha']
          simp only [extTheta,if_neg hb,if_neg hb']
          have hh := hs (a-20) 19 (by omega) (by decide)
          linarith
        · simp [extTheta,ha,ha',hb,hb']

theorem wall_first (k : ℕ) (hk : k < 13) : wall k < 20 := by
  interval_cases k <;> decide

theorem wall_period (k : ℕ) (hk : k < 13) : wall (k+13) = wall k+20 := by
  interval_cases k <;> decide

theorem ext_sep (x : Fin 7 → ℝ) (p : FiniteOrder x)
    (a b : ℕ) (hab : a < b) (hgap : b < a+20) (hb : b < 40) :
    4 ≤ sqDist (extRadius p.radius a) (extRadius p.radius b)
      (Real.cos (extTheta p.theta b-extTheta p.theta a)) := by
  by_cases h₁ : b < 20
  · have h₂ : a < 20 := by omega
    simpa [extTheta,extRadius,h₁,h₂] using p.separated a b h₂ h₁ (by omega)
  · by_cases h₂ : a < 20
    · have hsep := p.separated a (b-20) h₂ (by omega) (by omega)
      rw [ext_first _ _ h₂,ext_second _ _ (by omega) hb]
      simp only [extRadius,if_pos h₂,if_neg h₁]
      rw [show p.theta (b-20)+2*Real.pi-p.theta a =
        (p.theta (b-20)-p.theta a)+2*Real.pi by ring,Real.cos_add_two_pi]
      exact hsep
    · have hsep := p.separated (a-20) (b-20) (by omega) (by omega) (by omega)
      rw [ext_second p.theta a (by omega) (by omega),ext_second p.theta b (by omega) hb]
      simp only [extRadius,if_neg h₂,if_neg h₁]
      rw [show p.theta (b-20)+2*Real.pi-(p.theta (a-20)+2*Real.pi) =
        p.theta (b-20)-p.theta (a-20) by ring]
      exact hsep

noncomputable def unroll (x : Fin 7 → ℝ) (p : FiniteOrder x) : Unrolled x where
  theta := extTheta p.theta
  radius := extRadius p.radius
  mono := ext_mono _ p.sorted p.span
  theta_period := by
    intro k hk
    rw [ext_second _ _ (by omega) (by omega),ext_first _ _ hk]
    simp
  radius_period := by
    intro k hk
    simp [extRadius,hk,show ¬ k+20 < 20 by omega]
  core_radius := by
    intro i
    simpa [extRadius,core_bound i] using p.core_radius i
  wall_radius := by
    intro k hk
    by_cases h : k < 13
    · simpa [extRadius,wall_first k h] using p.wall_radius k h
    · have he : k-13+13 = k := by omega
      have h' : k-13 < 13 := by omega
      have hw := wall_period (k-13) h'
      rw [he] at hw
      rw [hw]
      simp [extRadius,show ¬ wall (k-13)+20 < 20 by omega,p.wall_radius _ h']
  separated := ext_sep x p

theorem feasible_of_finite_order (x : Fin 7 → ℝ) (p : FiniteOrder x)
    (hr : ∀ i, 0 ≤ x i ∧ rad (x i)^2 ≤ (B : ℝ)^2-4) :
    Feasible x :=
  feasible x (unroll x p) hr

#print axioms feasible_of_finite_order

end CirclePacking21.OrderedChains
