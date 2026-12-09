import CirclePacking21Cosine
import CirclePacking21Geometry
import CirclePacking21Trace

/-! Rational angular certificates and the concrete weights of the
seven-core localization. Missing entries use zero, a valid weaker bound.
No floating-point angle or claimed cycle weight is trusted. -/
namespace CirclePacking21.Table

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.Cosine

def B : ℚ := 42523174751 / 10000000000
def q : ℚ := 1408220390904083912001 / 425231747510000000000
def grid : ℚ := 34359738368
def S : ℚ := 10000000000000000
def alpha : ℤ := 4747784708900813
def tau : ℤ := 62831853071795865

def radius (i : ℤ) : ℚ := q * i / grid
def angle (w : ℤ) : ℚ := w / S

/-- The exact comparison used by the archived rational arccos routine. -/
def validAngle (r s a : ℚ) : Prop :=
  0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ a ∧
    (a = 0 ∨ r+s < 2 ∨
      (0 < r ∧ 0 < s ∧ a ≤ 314159265358979323846 / 100000000000000000000 ∧
        r^2+s^2-4 ≤ 2*r*s*poly38 a))

instance (r s a : ℚ) : Decidable (validAngle r s a) := by
  unfold validAngle
  infer_instance

theorem validAngle_sound (r s a : ℚ) (theta : ℝ)
    (h : validAngle r s a) (ht : 0 ≤ theta)
    (hsep : 4 ≤ sqDist (r : ℝ) (s : ℝ) (Real.cos theta)) :
    (a : ℝ) ≤ theta := by
  obtain ⟨hr, hs, ha, hc⟩ := h
  apply corner_certificate (r : ℝ) (s : ℝ) (a : ℝ) theta
    (by exact_mod_cast hr) (by exact_mod_cast hs) ht hsep
  rcases hc with hz | himp | ⟨hrp,hsp,hpi,hpoly⟩
  · left
    exact_mod_cast hz
  · right
    left
    exact_mod_cast himp
  · right
    right
    have hp : (a : ℝ) ≤ Real.pi := by
      have hp' : (a : ℝ) ≤ ((314159265358979323846 / 100000000000000000000 : ℚ) : ℝ) := by
        exact_mod_cast hpi
      norm_num at hp'
      linarith [Real.pi_gt_d20]
    have hcos := rat38_sound a (poly38 a) ha hpi le_rfl
    have hr' : (0 : ℝ) < r := by exact_mod_cast hrp
    have hs' : (0 : ℝ) < s := by exact_mod_cast hsp
    have hpoly' : (r : ℝ)^2+(s : ℝ)^2-4 ≤
        2*(r : ℝ)*(s : ℝ)*((poly38 a : ℚ) : ℝ) := by
      exact_mod_cast hpoly
    exact ⟨hr',hs',hp,hpoly'.trans
      (mul_le_mul_of_nonneg_left hcos (by positivity))⟩

def lookup {K : Type} [DecidableEq K] : List (K × ℤ) → K → ℤ
  | [], _ => 0
  | (a,v)::xs, k => if a=k then v else lookup xs k

theorem lookup_sound {K : Type} [DecidableEq K] (P : K → ℤ → Prop)
    (xs : List (K × ℤ)) (k : K) (hz : P k 0)
    (h : ∀ e ∈ xs, P e.1 e.2) :
    P k (lookup xs k) := by
  induction xs with
  | nil => exact hz
  | cons e es ih =>
    obtain ⟨a,v⟩ := e
    by_cases he : a=k
    · subst a
      simpa [lookup] using h (k,v) (by simp)
    · rw [lookup, if_neg he]
      exact ih (fun e hm => h e (by simp [hm]))

abbrev HTable := List (ℤ × ℤ)
abbrev DTable := List ((ℤ × ℤ) × ℤ)

def wallOK (e : ℤ × ℤ) : Prop :=
  validAngle (radius e.1) B (angle e.2)

instance (e : ℤ × ℤ) : Decidable (wallOK e) := by
  unfold wallOK
  infer_instance

def pairOK (e : (ℤ × ℤ) × ℤ) : Prop :=
  validAngle (radius e.1.1) (radius e.1.2) (angle e.2)

instance (e : (ℤ × ℤ) × ℤ) : Decidable (pairOK e) := by
  unfold pairOK
  infer_instance

def H (h : HTable) (a : ℤ) : ℤ := lookup h a
def D (d : DTable) (a b : ℤ) : ℤ := lookup d (min a b, max a b)

/-- Number of preceding outer centers at each of the seven core labels.
Differences modulo 13 implement the canonical word (1,2,2,2,2,2,2). -/
def before (i : Fin 7) : ℤ := (![0,1,3,5,7,9,11] : Fin 7 → ℤ) i

def arcCount (i j : Fin 7) : ℤ :=
  before j - before i + (if j < i then 13 else 0)

def lo (b : Box 7) (i : Fin 7) : ℤ := max 0 (b.lo i)
def hi (b : Box 7) (i : Fin 7) : ℤ := max 0 (b.hi i)

def pairMin (d : DTable) (b : Box 7) (i j : Fin 7) : ℤ :=
  min (min (D d (lo b i) (lo b j)) (D d (lo b i) (hi b j)))
      (min (D d (hi b i) (lo b j)) (D d (hi b i) (hi b j)))

def weights (h : HTable) (d : DTable) (b : Box 7) : Weights 7 :=
  fun i j => if i = j then 0 else
    max (pairMin d b i j) (H h (lo b i)+H h (lo b j)+(arcCount i j-1)*alpha)
      - (if j < i then tau else 0)

/-- For an actual radial box, each checked corner entry supplies the
necessary angular inequality. This does not yet identify the cyclic
polar configuration with arbitrary Cartesian packings. -/
theorem corners_sound (l r u a s b theta : ℝ) (d : ℚ)
    (hl : l ≤ r) (hu : r ≤ u) (ha : a ≤ s) (hb : s ≤ b)
    (hsep : 4 ≤ sqDist r s (Real.cos theta))
    (ht : 0 ≤ theta)
    (ll lu ul uu : ℚ)
    (hl' : (ll : ℝ) = l) (hu' : (lu : ℝ) = u)
    (ha' : (ul : ℝ) = a) (hb' : (uu : ℝ) = b)
    (hll : validAngle ll ul d) (hlu : validAngle ll uu d)
    (hul : validAngle lu ul d) (huu : validAngle lu uu d) :
    (d : ℝ) ≤ theta := by
  apply interval_angle l r u a s b theta (d : ℝ) hl hu ha hb hsep
  · intro h
    apply validAngle_sound ll ul d theta hll ht
    simpa only [hl',ha'] using h
  · intro h
    apply validAngle_sound ll uu d theta hlu ht
    simpa only [hl',hb'] using h
  · intro h
    apply validAngle_sound lu ul d theta hul ht
    simpa only [hu',ha'] using h
  · intro h
    apply validAngle_sound lu uu d theta huu ht
    simpa only [hu',hb'] using h

end CirclePacking21.Table
