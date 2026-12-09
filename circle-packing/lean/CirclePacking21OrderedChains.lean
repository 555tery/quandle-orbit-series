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
  interval_cases k <;> decide

theorem wall_mono (a b : ℕ) (hab : a ≤ b) (hb : b < 26) : wall a ≤ wall b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact le_rfl
  | succ b ih =>
    by_cases he : a = b+1
    · subst a
      exact le_rfl
    · have hle : a ≤ b := by omega
      exact (ih hle (by omega)).trans (wall_next b hb).le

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
    linarith only [hsep]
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

end CirclePacking21.OrderedChains
