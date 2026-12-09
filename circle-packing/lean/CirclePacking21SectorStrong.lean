import CirclePacking21Sector

/-! Sharper radius-independent angular cover using the already checked
degree-22 lower cosine polynomial. -/
namespace CirclePacking21.SectorStrong

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.Table
open CirclePacking21.Cosine
open CirclePacking21.Sector (slice Fits)
open scoped BigOperators
set_option maxHeartbeats 0

def chord {K : Type*} [Field K] (d : K) : K := 2*(1-poly22 d)

theorem chord_cast (d : ℚ) : ((chord d : ℚ):ℝ) = chord (d : ℝ) := by
  simp [chord,poly22_cast]

theorem chord_nonneg (d : ℝ) (hd : 0 ≤ d) (hp : d ≤ Real.pi) :
    0 ≤ chord d := by
  unfold chord
  linarith [poly22_le_cos d hd hp,Real.cos_le_one d]

theorem corner_bound (r s d t : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : 0 ≤ d) (hp : d ≤ Real.pi) (ht : |t| ≤ d) :
    sqDist r s (Real.cos t) ≤ (r-s)^2+r*s*chord d := by
  have hm : Real.cos d ≤ Real.cos |t| := by
    rcases eq_or_lt_of_le ht with he | hl
    · rw [he]
    · exact (Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hp hl).le
  rw [Real.cos_abs] at hm
  have hc := (poly22_le_cos d hd hp).trans hm
  have h := mul_nonneg (mul_nonneg hr hs) (sub_nonneg.mpr hc)
  unfold sqDist chord
  nlinarith

theorem cell (l u d r s t : ℝ) (hl : 0 ≤ l)
    (hr : l ≤ r ∧ r ≤ u) (hs : l ≤ s ∧ s ≤ u)
    (hd : 0 ≤ d) (hp : d ≤ Real.pi) (ht : |t| ≤ d)
    (hdiag : u^2*chord d < 4) (hcross : (u-l)^2+l*u*chord d < 4) :
    sqDist r s (Real.cos t) < 4 := by
  have hlu : l ≤ u := hr.1.trans hr.2
  have hu : 0 ≤ u := hl.trans hlu
  have hlow : l^2*chord d ≤ u^2*chord d := by
    apply mul_le_mul_of_nonneg_right _ (chord_nonneg d hd hp)
    nlinarith [mul_nonneg (sub_nonneg.mpr hlu) (add_nonneg hu hl)]
  have hll := corner_bound l l d t hl hl hd hp ht
  have hlu' := corner_bound l u d t hl hu hd hp ht
  have hul := corner_bound u l d t hu hl hd hp ht
  have huu := corner_bound u u d t hu hu hd hp ht
  apply lt_of_le_of_lt (distance_four_corners l r u l s u (Real.cos t)
    hr.1 hr.2 hs.1 hs.2)
  apply max_lt <;> apply max_lt <;> nlinarith

theorem capacity {n a b : ℕ} (r t : Fin n → ℝ) (L U P : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hL : 0 ≤ L) (hU : L ≤ U) (hP : 0 ≤ P)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ U)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ P)
    (hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i)))
    (hda : P/(a:ℝ) ≤ Real.pi) (hdb : P/(b:ℝ) ≤ Real.pi)
    (h1 : L^2 < 4) (h2 : L^2*chord (P/(a:ℝ)) < 4)
    (h3 : U^2*chord (P/(b:ℝ)) < 4)
    (h4 : (U-L)^2+L*U*chord (P/(b:ℝ)) < 4) :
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
      have hcross : (L-0)^2+0*L*chord d₁ < 4 := by simpa using h1
      exact (not_lt_of_ge (hsep i j hn))
        (cell 0 L d₁ (r i) (r j) (t j-t i) (by norm_num) hi.1 hj.1 hd₁ hda hh h2 hcross)
    | inr k =>
      simp only [hc,Fits] at hi hj
      have hh : |t j-t i| ≤ d₂ := by
        apply abs_le.mpr
        constructor <;> linarith [hi.2.1,hi.2.2,hj.2.1,hj.2.2]
      exact (not_lt_of_ge (hsep i j hn))
        (cell L U d₂ (r i) (r j) (t j-t i) hL hi.1 hj.1 hd₂ hdb hh h3 h4)
  simpa using Fintype.card_le_of_injective f hinj

structure Spec where
  P : ℕ
  L : ℕ
  a : ℕ
  b : ℕ

def spec (p : Fin 11) : Spec := (![⟨589,1971,1,1⟩,⟨1124,1871,1,2⟩,
  ⟨1340,1590,1,3⟩,⟨1774,1987,2,3⟩,⟨2252,1871,2,4⟩,
  ⟨2502,1706,2,5⟩,⟨2960,1987,3,5⟩,⟨3379,1871,3,6⟩,
  ⟨3640,1739,3,7⟩,⟨4145,1987,4,7⟩,⟨4507,1871,4,8⟩] : Fin 11 → Spec) p

def width (p : Fin 11) : ℚ := (spec p).P/1000
def cut (p : Fin 11) : ℚ := (spec p).L/1000

def checkSpec (p : Fin 11) : Prop :=
  0 < (spec p).a ∧ 0 < (spec p).b ∧
  (spec p).a+(spec p).b = p.val+2 ∧
  0 ≤ cut p ∧ cut p ≤ 3312/1000 ∧ 0 ≤ width p ∧
  width p/(spec p).a ≤ 3 ∧ width p/(spec p).b ≤ 3 ∧
  (cut p)^2 < 4 ∧
  (cut p)^2*chord (width p/(spec p).a) < 4 ∧
  (3312/1000:ℚ)^2*chord (width p/(spec p).b) < 4 ∧
  (3312/1000-cut p)^2+cut p*(3312/1000)*chord (width p/(spec p).b) < 4

theorem checked (p : Fin 11) : checkSpec p := by
  fin_cases p <;> norm_num [checkSpec,spec,width,cut,chord,poly22]

/-- The eleven universal angular span bounds, for 3 through 13 core
centers. In particular no per-composition radial search is needed. -/
theorem span_lower (p : Fin 11) (r t : Fin (p.val+3) → ℝ)
    (T : ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 3312/1000)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ T)
    (hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (r i) (r j) (Real.cos (t j-t i))) :
    (width p : ℝ) < T := by
  by_contra! hT
  obtain ⟨ha,hb,hn,hL,hU,hP,hda,hdb,h1,h2,h3,h4⟩ := checked p
  have hda' : (width p : ℝ)/((spec p).a : ℝ) ≤ 3 := by exact_mod_cast hda
  have hdb' : (width p : ℝ)/((spec p).b : ℝ) ≤ 3 := by exact_mod_cast hdb
  have hpi : (3:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hcap := capacity (a := (spec p).a) (b := (spec p).b)
    r t (cut p : ℝ) (3312/1000) (width p : ℝ) ha hb
    (by exact_mod_cast hL) (by exact_mod_cast hU) (by exact_mod_cast hP)
    hr (fun i => ⟨(ht i).1,(ht i).2.trans hT⟩) hsep
    (hda'.trans hpi) (hdb'.trans hpi)
    (by exact_mod_cast h1)
    (by
      have h : (((cut p)^2*chord (width p/(spec p).a) : ℚ):ℝ) < 4 := by exact_mod_cast h2
      push_cast at h
      simpa only [chord_cast] using h)
    (by
      have h : ((((3312/1000:ℚ)^2*chord (width p/(spec p).b)) : ℚ):ℝ) < 4 := by exact_mod_cast h3
      push_cast at h
      simpa only [chord_cast] using h)
    (by
      have h : (((3312/1000-cut p)^2+cut p*(3312/1000)*chord (width p/(spec p).b) : ℚ):ℝ) < 4 := by exact_mod_cast h4
      push_cast at h
      simpa only [chord_cast] using h)
  omega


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

end CirclePacking21.SectorStrong
