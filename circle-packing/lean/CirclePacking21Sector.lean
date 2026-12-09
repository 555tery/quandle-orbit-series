import CirclePacking21TablePilot

/-! Radius-independent sector capacity. A two-ring angular cover gives
one analytic obstruction for entire families of cyclic compositions.
The cells have strict diameter < 2, so each contains at most one center. -/
namespace CirclePacking21.Sector

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.Table
open scoped BigOperators
set_option maxHeartbeats 0

theorem corner_bound (r s d t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : 0 ≤ d) (ht : |t| ≤ d) :
    sqDist r s (Real.cos t) ≤ (r-s)^2+r*s*d^2 := by
  have hab := abs_le.mp ht
  have ht2 : t^2 ≤ d^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab.2) (by linarith : 0 ≤ d+t)]
  have hc : 1-d^2/2 ≤ Real.cos t := by
    have h := Real.one_sub_sq_div_two_le_cos (x := t)
    linarith
  have hp := mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hc)
  unfold sqDist
  nlinarith

/-- Uniform diameter certificate for one radial/angular cell. -/
theorem cell (l u d r s t : ℝ) (hl : 0 ≤ l)
    (hr : l ≤ r ∧ r ≤ u) (hs : l ≤ s ∧ s ≤ u)
    (hd : 0 ≤ d) (ht : |t| ≤ d)
    (hdiag : u^2*d^2 < 4) (hcross : (u-l)^2+l*u*d^2 < 4) :
    sqDist r s (Real.cos t) < 4 := by
  have hlu : l ≤ u := hr.1.trans hr.2
  have hu : 0 ≤ u := hl.trans hlu
  have hlow : l^2*d^2 ≤ u^2*d^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
    nlinarith [mul_nonneg (sub_nonneg.mpr hlu) (add_nonneg hu hl)]
  have hll := corner_bound l l d t hl hl hd ht
  have hlu' := corner_bound l u d t hl hu hd ht
  have hul := corner_bound u l d t hu hl hd ht
  have huu := corner_bound u u d t hu hu hd ht
  have h := distance_four_corners l r u l s u (Real.cos t)
    hr.1 hr.2 hs.1 hs.2
  apply lt_of_le_of_lt h
  apply max_lt <;> apply max_lt <;> nlinarith

/-- Cover a closed angular interval by n closed subintervals of width d.
No floor-rounding assumption is needed, including boundary points. -/
theorem slice (n : ℕ) (d t : ℝ) (hn : 0 < n) (hd : 0 ≤ d)
    (ht : 0 ≤ t) (hu : t ≤ (n:ℝ)*d) :
    ∃ i : Fin n, (i.val:ℝ)*d ≤ t ∧ t ≤ ((i.val:ℝ)+1)*d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : (n:ℝ)*d ≤ t
    · refine ⟨⟨n,by omega⟩,h,?_⟩
      push_cast at hu
      exact hu
    · have hn' : 0 < n := by
        by_contra! hz
        have he : n = 0 := by omega
        subst n
        simp at h
        exact h ht
      obtain ⟨i,hi⟩ := ih hn' (le_of_lt (lt_of_not_ge h))
      exact ⟨i.castSucc,hi⟩

def Fits {a b : ℕ} (L U d₁ d₂ r t : ℝ) : Sum (Fin a) (Fin b) → Prop
  | .inl i => (0 ≤ r ∧ r ≤ L) ∧
      (i.val:ℝ)*d₁ ≤ t ∧ t ≤ ((i.val:ℝ)+1)*d₁
  | .inr i => (L ≤ r ∧ r ≤ U) ∧
      (i.val:ℝ)*d₂ ≤ t ∧ t ≤ ((i.val:ℝ)+1)*d₂

/-- A sector of span P, outer radius U, has capacity at most a+b if
the two rings admit a and b angular cells with strict diameter bounds. -/
theorem capacity {n a b : ℕ} (r t : Fin n → ℝ) (L U P : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hL : 0 ≤ L) (hU : L ≤ U) (hP : 0 ≤ P)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ U)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ P)
    (hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i)))
    (h1 : L^2 < 4) (h2 : L^2*(P/(a:ℝ))^2 < 4)
    (h3 : U^2*(P/(b:ℝ))^2 < 4)
    (h4 : (U-L)^2+L*U*(P/(b:ℝ))^2 < 4) :
    n ≤ a+b := by
  classical
  let d₁ := P/(a:ℝ)
  let d₂ := P/(b:ℝ)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd₁ : 0 ≤ d₁ := div_nonneg hP ha'.le
  have hd₂ : 0 ≤ d₂ := div_nonneg hP hb'.le
  have hA : (a:ℝ)*d₁ = P := by dsimp [d₁]; field_simp
  have hB : (b:ℝ)*d₂ = P := by dsimp [d₂]; field_simp
  have hex (i : Fin n) : ∃ c : Sum (Fin a) (Fin b), Fits L U d₁ d₂ (r i) (t i) c := by
    by_cases h : r i ≤ L
    · obtain ⟨j,hj⟩ := slice a d₁ (t i) ha hd₁ (ht i).1 (by rw [hA]; exact (ht i).2)
      exact ⟨.inl j,⟨⟨(hr i).1,h⟩,hj⟩⟩
    · obtain ⟨j,hj⟩ := slice b d₂ (t i) hb hd₂ (ht i).1 (by rw [hB]; exact (ht i).2)
      exact ⟨.inr j,⟨⟨le_of_lt (lt_of_not_ge h),(hr i).2⟩,hj⟩⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j heq
    by_contra hn
    have hi := hf i
    have hj := hf j
    rw [heq] at hi
    cases hc : f j with
    | inl k =>
      simp only [hc,Fits] at hi hj
      have hh : |t j-t i| ≤ d₁ := by
        apply abs_le.mpr
        constructor <;> linarith [hi.2.1,hi.2.2,hj.2.1,hj.2.2]
      have hcross : (L-0)^2+0*L*d₁^2 < 4 := by simpa using h1
      exact (not_lt_of_ge (hsep i j hn))
        (cell 0 L d₁ (r i) (r j) (t j-t i) (by norm_num) hi.1 hj.1 hd₁ hh h2 hcross)
    | inr k =>
      simp only [hc,Fits] at hi hj
      have hh : |t j-t i| ≤ d₂ := by
        apply abs_le.mpr
        constructor <;> linarith [hi.2.1,hi.2.2,hj.2.1,hj.2.2]
      exact (not_lt_of_ge (hsep i j hn))
        (cell L U d₂ (r i) (r j) (t j-t i) hL hi.1 hj.1 hd₂ hh h3 h4)
  simpa using Fintype.card_le_of_injective f hinj

structure Spec where
  P : ℕ
  L : ℕ
  a : ℕ
  b : ℕ

def spec (p : Fin 11) : Spec := (![⟨586,1999,1,1⟩,⟨1090,1832,1,2⟩,
  ⟨1278,1563,1,3⟩,⟨1750,1990,2,3⟩,⟨2180,1832,2,4⟩,
  ⟨2400,1662,2,5⟩,⟨2920,1990,3,5⟩,⟨3270,1832,3,6⟩,
  ⟨3510,1999,4,6⟩,⟨4060,1969,4,7⟩,⟨4360,1832,4,8⟩] : Fin 11 → Spec) p

def width (p : Fin 11) : ℚ := (spec p).P/1000
def cut (p : Fin 11) : ℚ := (spec p).L/1000

def checkSpec (p : Fin 11) : Prop :=
  0 < (spec p).a ∧ 0 < (spec p).b ∧
  (spec p).a+(spec p).b = p.val+2 ∧
  0 ≤ cut p ∧ cut p ≤ 3312/1000 ∧ 0 ≤ width p ∧
  (cut p)^2 < 4 ∧
  (cut p)^2*(width p/(spec p).a)^2 < 4 ∧
  (3312/1000:ℚ)^2*(width p/(spec p).b)^2 < 4 ∧
  (3312/1000-cut p)^2+cut p*(3312/1000)*(width p/(spec p).b)^2 < 4

theorem checked (p : Fin 11) : checkSpec p := by
  fin_cases p <;> norm_num [checkSpec,spec,width,cut]

/-- The eleven universal angular span bounds, for 3 through 13 core
centers. In particular no per-composition radial search is needed. -/
theorem span_lower (p : Fin 11) (r t : Fin (p.val+3) → ℝ)
    (T : ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 3312/1000)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ T)
    (hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i))) :
    (width p : ℝ) < T := by
  by_contra! hT
  obtain ⟨ha,hb,hn,hL,hU,hP,h1,h2,h3,h4⟩ := checked p
  have hcap := capacity (a := (spec p).a) (b := (spec p).b)
    r t (cut p : ℝ) (3312/1000) (width p : ℝ) ha hb
    (by exact_mod_cast hL) (by exact_mod_cast hU) (by exact_mod_cast hP)
    hr (fun i => ⟨(ht i).1,(ht i).2.trans hT⟩) hsep
    (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by exact_mod_cast h3) (by exact_mod_cast h4)
  omega

/-- General radius-independent angular graph. L counts the core steps
and C the outer centers along each directed arc. -/
def beta (L : ℕ) : ℤ :=
  if h : 2 ≤ L ∧ L ≤ 12 then
    ((spec ⟨L-2,by omega⟩).P : ℤ)*10000000000000 else 0

def weight {n : ℕ} (L C : Fin n → Fin n → ℕ) : Weights n := fun i j =>
  if i = j then 0 else
    max (beta (L i j)) (((C i j-1 : ℕ) : ℤ)*alpha) -
      (if j < i then tau else 0)

/-- The radius-free graph exclusion is independent of a concrete gap
word. Span lower bounds are furnished by span_lower and the ordinary
outer-chain inequalities. -/
theorem graph_sound {n : ℕ} (L C : Fin n → Fin n → ℕ) (t : Fin n → ℝ)
    (hs : ∀ i j, i ≠ j →
      (beta (L i j) : ℝ) ≤
        (10000000000000000:ℝ)*(t j-t i+(if j < i then 2*Real.pi else 0)))
    (hc : ∀ i j, i ≠ j →
      ((C i j-1 : ℕ) : ℝ)*(alpha : ℝ) ≤
        (10000000000000000:ℝ)*(t j-t i+(if j < i then 2*Real.pi else 0))) :
    Respects (weight L C) (fun i => (10000000000000000:ℝ)*t i) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp [weight]
  · have h₁ := hs i j h
    have h₂ := hc i j h
    have hturn : (10000000000000000:ℝ)*(2*Real.pi) ≤ (tau:ℝ) := by
      norm_num [tau]
      linarith [Real.pi_lt_d20]
    have hm : ((max (beta (L i j)) (((C i j-1 : ℕ) : ℤ)*alpha) : ℤ):ℝ) ≤
        (10000000000000000:ℝ)*(t j-t i+(if j < i then 2*Real.pi else 0)) := by
      rcases le_total (beta (L i j)) (((C i j-1 : ℕ) : ℤ)*alpha) with hle | hle
      · rw [max_eq_right hle]
        push_cast
        exact h₂
      · rw [max_eq_left hle]
        exact h₁
    unfold weight
    rw [if_neg h]
    by_cases hw : j < i <;> simp only [hw,if_true,if_false,Int.cast_sub,Int.cast_zero] at hm ⊢ <;> nlinarith

#print axioms capacity
#print axioms span_lower
#print axioms graph_sound

end CirclePacking21.Sector
