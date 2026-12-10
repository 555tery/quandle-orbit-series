import CirclePacking21Polar

/-! Reuse the checked rational angle predicate on the original coarse
and fine grids, rather than regenerating the search at a new resolution.
All missing table entries are conservatively zero. -/
namespace CirclePacking21.CoarseTable

open CirclePacking21.Global CirclePacking21.Geometry CirclePacking21.Table
open scoped BigOperators

def radius (N : ℕ) (i : ℤ) : ℚ := q*i/N
def angle (w : ℤ) : ℚ := w/100000000

noncomputable def rad (N : ℕ) (x : ℝ) : ℝ := ((q : ℝ)/N)*x

theorem rad_cast (N : ℕ) (i : ℤ) :
    (radius N i : ℝ) = rad N (i:ℝ) := by
  simp [radius,rad] <;> ring

theorem ang_cast (w : ℤ) : (angle w:ℝ) = (w:ℝ)/100000000 := by
  simp [angle]

theorem step_nonneg (N : ℕ) : 0 ≤ (q:ℝ)/N := by
  apply div_nonneg
  · norm_num [q]
  · positivity

theorem radius_nonneg (N : ℕ) (i : ℤ) (h : 0 ≤ i) : 0 ≤ radius N i := by
  have hh : (0:ℝ) ≤ (radius N i : ℝ) := by
    rw [rad_cast]
    exact mul_nonneg (step_nonneg N) (by exact_mod_cast h)
  exact_mod_cast hh

def wallOK (N : ℕ) (e : ℤ × ℤ) : Prop :=
  validAngle (radius N (max 0 e.1)) B (angle e.2)

def pairOK (N : ℕ) (e : (ℤ × ℤ) × ℤ) : Prop :=
  validAngle (radius N (max 0 e.1.1)) (radius N (max 0 e.1.2)) (angle e.2)


instance (N : ℕ) (e : ℤ × ℤ) : Decidable (wallOK N e) := by
  unfold wallOK
  infer_instance

instance (N : ℕ) (e : (ℤ × ℤ) × ℤ) : Decidable (pairOK N e) := by
  unfold pairOK
  infer_instance


/-! Integer-only angular certification. The polynomial is the exact
degree-38 Taylor polynomial evaluated by Horner's rule after clearing
a common positive denominator. No rational normalization or gcd is
needed during the individual row checks. -/

def polyDen : ℤ := 5230226174666011117600072241000742912000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def polyNum (a : ℤ) : ℤ :=
  (5230226174666011117600072241000742912000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-261511308733300555880003612050037145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((2179260906110837965666696767083642880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-7264203020369459885555655890278809600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((12971791107802606938492242661212160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-14413101230891785487213602956902400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((10919016084008928399404244664320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-5999459386818092527145189376000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((2499774744507538552977162240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-816919851146254429077504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((214978908196382744494080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-46532231211338256384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((8429752031039539200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-1296884927852236800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((171545625377280000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-19717887974400000000000000000000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((1987690320000000000000000000000000000000000000000000000000 : ℤ) + a^2 * ((-177156000000000000000000000000000000000 : ℤ) + a^2 * ((14060000000000000000 : ℤ) + a^2 * ((-1 : ℤ))))))))))))))))))))

theorem polyNum_cast (a : ℤ) :
    (polyNum a : ℚ) = (polyDen : ℚ) *
      CirclePacking21.Cosine.poly38 ((a : ℚ)/100000000) := by
  unfold polyNum polyDen CirclePacking21.Cosine.poly38
  push_cast
  norm_num <;> ring

def intAngleOK (d r s a : ℤ) : Prop :=
  0 < d ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ a ∧
    (a = 0 ∨ r+s < 2*d ∨
      (0 < r ∧ 0 < s ∧ a ≤ 314159265 ∧
        (r^2+s^2-4*d^2)*polyDen ≤ 2*r*s*polyNum a))

instance (d r s a : ℤ) : Decidable (intAngleOK d r s a) := by
  unfold intAngleOK
  infer_instance

/-- All arithmetic comparisons in the integer checker imply precisely
the rational predicate used by the existing geometric soundness proof. -/
theorem intAngle_sound (d r s a : ℤ) (h : intAngleOK d r s a) :
    validAngle ((r:ℚ)/d) ((s:ℚ)/d) ((a:ℚ)/100000000) := by
  obtain ⟨hd,hr,hs,ha,hrest⟩ := h
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hr' : (0:ℚ) ≤ r := by exact_mod_cast hr
  have hs' : (0:ℚ) ≤ s := by exact_mod_cast hs
  have ha' : (0:ℚ) ≤ a := by exact_mod_cast ha
  refine ⟨div_nonneg hr' hd'.le,div_nonneg hs' hd'.le,by positivity,?_⟩
  rcases hrest with hz | hsum | ⟨hrp,hsp,hpi,hpoly⟩
  · left
    simp [hz]
  · right
    left
    rw [← add_div,div_lt_iff₀ hd']
    exact_mod_cast hsum
  · right
    right
    refine ⟨div_pos (by exact_mod_cast hrp) hd',
      div_pos (by exact_mod_cast hsp) hd',?_,?_⟩
    · have hpi' : (a:ℚ) ≤ 314159265 := by exact_mod_cast hpi
      calc
        (a:ℚ)/100000000 ≤ 314159265/100000000 := by gcongr
        _ ≤ _ := by norm_num
    · have hden : (0:ℚ) < polyDen := by norm_num [polyDen]
      have hc : ((r:ℚ)^2+(s:ℚ)^2-4*(d:ℚ)^2)*(polyDen:ℚ) ≤
          2*(r:ℚ)*(s:ℚ)*(polyNum a:ℚ) := by exact_mod_cast hpoly
      rw [polyNum_cast] at hc
      have hscl : (r:ℚ)^2+(s:ℚ)^2-4*(d:ℚ)^2 ≤
          2*(r:ℚ)*(s:ℚ)*CirclePacking21.Cosine.poly38 ((a:ℚ)/100000000) := by
        apply le_of_mul_le_mul_right _ hden
        convert hc using 1 <;> ring
      apply le_of_mul_le_mul_right _ (pow_pos hd' 2)
      convert hscl using 1 <;> field_simp <;> ring

def radiusDen (N : ℕ) : ℤ := 425231747510000000000 * (N:ℤ)
def radiusNum (i : ℤ) : ℤ := 1408220390904083912001 * max 0 i
def wallNum (N : ℕ) : ℤ := 1808220390904083912001 * (N:ℤ)

theorem radius_int_ratio (N : ℕ) (i : ℤ) :
    (radiusNum i : ℚ)/(radiusDen N:ℚ) = radius N (max 0 i) := by
  unfold radiusNum radiusDen radius
  push_cast
  norm_num [q]
  by_cases hn : (N:ℚ) = 0
  · simp [hn]
  · field_simp <;> ring

theorem wall_int_ratio (N : ℕ) (hN : N ≠ 0) :
    (wallNum N : ℚ)/(radiusDen N:ℚ) = B := by
  have hn : (N:ℚ) ≠ 0 := by exact_mod_cast hN
  unfold wallNum radiusDen
  push_cast
  norm_num [B]
  field_simp <;> ring

def wallIntOK (N : ℕ) (e : ℤ × ℤ) : Prop :=
  intAngleOK (radiusDen N) (radiusNum e.1) (wallNum N) e.2

def pairIntOK (N : ℕ) (e : (ℤ × ℤ) × ℤ) : Prop :=
  intAngleOK (radiusDen N) (radiusNum e.1.1) (radiusNum e.1.2) e.2

instance (N : ℕ) (e : ℤ × ℤ) : Decidable (wallIntOK N e) := by
  unfold wallIntOK
  infer_instance

instance (N : ℕ) (e : (ℤ × ℤ) × ℤ) : Decidable (pairIntOK N e) := by
  unfold pairIntOK
  infer_instance

theorem wallInt_sound (N : ℕ) (e : ℤ × ℤ) (h : wallIntOK N e) :
    wallOK N e := by
  have hn : N ≠ 0 := by
    intro he
    subst N
    have hh := h.1
    norm_num [radiusDen] at hh
  have hv := intAngle_sound _ _ _ _ h
  rw [radius_int_ratio,wall_int_ratio N hn] at hv
  exact hv

theorem pairInt_sound (N : ℕ) (e : (ℤ × ℤ) × ℤ) (h : pairIntOK N e) :
    pairOK N e := by
  have hv := intAngle_sound _ _ _ _ h
  rw [radius_int_ratio,radius_int_ratio] at hv
  exact hv

#print axioms intAngle_sound
#print axioms wallInt_sound
#print axioms pairInt_sound

/-- Check integer angle rows using kernel reduction of bounded batches.
The proof depends on the actual row values, not on external counters. -/
def wallRowsOK (N : ℕ) (h : HTable) : Bool :=
  h.all (fun e => decide (wallIntOK N e))

def pairRowsOK (N : ℕ) (d : DTable) : Bool :=
  d.all (fun e => decide (pairIntOK N e))

theorem wallRows_sound (N : ℕ) (h : HTable) (hc : wallRowsOK N h = true) :
    ∀ e ∈ h, wallOK N e := by
  intro e he
  exact wallInt_sound N e (of_decide_eq_true (List.all_eq_true.mp hc e he))

theorem pairRows_sound (N : ℕ) (d : DTable) (hc : pairRowsOK N d = true) :
    ∀ e ∈ d, pairOK N e := by
  intro e he
  exact pairInt_sound N e (of_decide_eq_true (List.all_eq_true.mp hc e he))

theorem rows_append {α : Type} (P : α → Prop) (a b : List α)
    (ha : ∀ e ∈ a, P e) (hb : ∀ e ∈ b, P e) :
    ∀ e ∈ a ++ b, P e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ha e he
  · exact hb e he

#print axioms wallRows_sound
#print axioms pairRows_sound

def H (h : HTable) (i : ℤ) : ℤ := lookup h (max 0 i)
def D (d : DTable) (i j : ℤ) : ℤ := lookup d (max 0 i,max 0 j)

theorem wall_lookup (N : ℕ) (h : HTable) (hh : ∀ e ∈ h, wallOK N e) (i : ℤ) :
    validAngle (radius N (max 0 i)) B (angle (H h i)) := by
  have h0 : wallOK N (max 0 i,0) := by
    unfold wallOK
    refine ⟨radius_nonneg _ _ (le_max_left _ _),by norm_num [B],
      by norm_num [angle],Or.inl (by norm_num [angle])⟩
  have hv := lookup_sound (fun j w => wallOK N (j,w)) h (max 0 i) h0 hh
  simpa [wallOK,H,max_assoc] using hv

theorem pair_lookup (N : ℕ) (d : DTable) (hd : ∀ e ∈ d, pairOK N e) (i j : ℤ) :
    validAngle (radius N (max 0 i)) (radius N (max 0 j)) (angle (D d i j)) := by
  have h0 : pairOK N ((max 0 i,max 0 j),0) := by
    unfold pairOK
    refine ⟨radius_nonneg _ _ (le_max_left _ _),radius_nonneg _ _ (le_max_left _ _),
      by norm_num [angle],Or.inl (by norm_num [angle])⟩
  have hv := lookup_sound (fun p w => pairOK N (p,w)) d (max 0 i,max 0 j) h0 hd
  simpa [pairOK,D,max_assoc] using hv


/-- A generated balanced search tree. Soundness needs no sorting
assumption: an unsuccessful lookup returns the certified zero bound.
A malformed tree can weaken pruning but cannot create a false bound. -/
inductive SearchTree (K : Type) where
  | empty
  | node (left : SearchTree K) (key : K) (value : ℤ) (right : SearchTree K)

def SearchTree.entries {K : Type} : SearchTree K → List (K × ℤ)
  | .empty => []
  | .node l k v r => l.entries ++ (k,v) :: r.entries

def SearchTree.get {K : Type} [DecidableEq K] (lt : K → K → Bool)
    (k : K) : SearchTree K → ℤ
  | .empty => 0
  | .node l a v r => if k = a then v else if lt k a then l.get lt k else r.get lt k

theorem SearchTree.get_sound {K : Type} [DecidableEq K] (lt : K → K → Bool)
    (P : K → ℤ → Prop) (k : K) (hz : P k 0) (t : SearchTree K)
    (h : ∀ e ∈ t.entries, P e.1 e.2) : P k (t.get lt k) := by
  induction t with
  | empty => exact hz
  | node l a v r ihl ihr =>
    by_cases he : k = a
    · subst a
      simpa [SearchTree.get] using h (k,v) (by simp [SearchTree.entries])
    · by_cases ht : lt k a = true
      · simp [SearchTree.get,he,ht]
        apply ihl
        intro e hm
        exact h e (by simp [SearchTree.entries,hm])
      · simp [SearchTree.get,he,ht]
        apply ihr
        intro e hm
        exact h e (by simp [SearchTree.entries,hm])

def fastH (h : SearchTree ℤ) (i : ℤ) : ℤ :=
  h.get (fun a b => decide (a < b)) (max 0 i)

def fastD (d : SearchTree (ℤ × ℤ)) (i j : ℤ) : ℤ :=
  d.get (fun a b => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))
    (max 0 i,max 0 j)

theorem fastH_valid (N : ℕ) (h : SearchTree ℤ)
    (hh : ∀ e ∈ h.entries, wallOK N e) (i : ℤ) :
    validAngle (radius N (max 0 i)) B (angle (fastH h i)) := by
  have h0 : wallOK N (max 0 i,0) := by
    unfold wallOK
    refine ⟨radius_nonneg _ _ (le_max_left _ _),by norm_num [B],
      by norm_num [angle],Or.inl (by norm_num [angle])⟩
  have hv := SearchTree.get_sound (fun a b : ℤ => decide (a < b))
    (fun j w => wallOK N (j,w)) (max 0 i) h0 h hh
  simpa [wallOK,fastH,max_assoc] using hv

theorem fastD_valid (N : ℕ) (d : SearchTree (ℤ × ℤ))
    (hd : ∀ e ∈ d.entries, pairOK N e) (i j : ℤ) :
    validAngle (radius N (max 0 i)) (radius N (max 0 j)) (angle (fastD d i j)) := by
  have h0 : pairOK N ((max 0 i,max 0 j),0) := by
    unfold pairOK
    refine ⟨radius_nonneg _ _ (le_max_left _ _),radius_nonneg _ _ (le_max_left _ _),
      by norm_num [angle],Or.inl (by norm_num [angle])⟩
  have hv := SearchTree.get_sound
    (fun a b : ℤ × ℤ => decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)))
    (fun p w => pairOK N (p,w)) (max 0 i,max 0 j) h0 d hd
  simpa [pairOK,fastD,max_assoc] using hv

#print axioms SearchTree.get_sound
#print axioms fastH_valid
#print axioms fastD_valid

theorem bounds {n : ℕ} (N : ℕ) (b : Box n) (x : Fin n → ℝ)
    (hx : InBox b x) (h0 : ∀ i, 0 ≤ x i) (i : Fin n) :
    (radius N (max 0 (b.lo i)) : ℝ) ≤ rad N (x i) ∧
      rad N (x i) ≤ (radius N (max 0 (b.hi i)) : ℝ) := by
  rw [rad_cast,rad_cast]
  unfold rad
  constructor
  · apply mul_le_mul_of_nonneg_left _ (step_nonneg N)
    rcases le_total (0:ℤ) (b.lo i) with h | h
    · rw [max_eq_right h]
      exact (hx i).1
    · rw [max_eq_left h]
      simpa using h0 i
  · apply mul_le_mul_of_nonneg_left _ (step_nonneg N)
    have hu : (b.hi i:ℝ) ≤ ((max 0 (b.hi i):ℤ):ℝ) := by
      exact_mod_cast le_max_right (0:ℤ) (b.hi i)
    exact (hx i).2.trans hu

def pairLower {n : ℕ} (d : DTable) (b : Box n) (i j : Fin n) : ℤ :=
  min (min (D d (b.lo i) (b.lo j)) (D d (b.lo i) (b.hi j)))
      (min (D d (b.hi i) (b.lo j)) (D d (b.hi i) (b.hi j)))

theorem pair_bound {n : ℕ} (N : ℕ) (d : DTable) (hd : ∀ e ∈ d, pairOK N e)
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x) (h0 : ∀ i, 0 ≤ x i)
    (i j : Fin n) (theta : ℝ) (ht : 0 ≤ theta)
    (hs : 4 ≤ sqDist (rad N (x i)) (rad N (x j)) (Real.cos theta)) :
    (angle (pairLower d b i j):ℝ) ≤ theta := by
  have bi := bounds N b x hx h0 i
  have bj := bounds N b x hx h0 j
  have hmin (a c : ℤ) (ha : a = b.lo i ∨ a = b.hi i)
      (hc : c = b.lo j ∨ c = b.hi j) :
      pairLower d b i j ≤ D d a c := by
    rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have corner (a c : ℤ) (ha : a = b.lo i ∨ a = b.hi i)
      (hc : c = b.lo j ∨ c = b.hi j)
      (hsep : 4 ≤ sqDist (radius N (max 0 a):ℝ) (radius N (max 0 c):ℝ) (Real.cos theta)) :
      (angle (pairLower d b i j):ℝ) ≤ theta := by
    have hv := validAngle_sound _ _ _ theta (pair_lookup N d hd a c) ht hsep
    apply le_trans _ hv
    rw [ang_cast,ang_cast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmin a c ha hc) (by norm_num)
  apply interval_angle _ _ _ _ _ _ theta _ bi.1 bi.2 bj.1 bj.2 hs
  · exact corner _ _ (Or.inl rfl) (Or.inl rfl)
  · exact corner _ _ (Or.inl rfl) (Or.inr rfl)
  · exact corner _ _ (Or.inr rfl) (Or.inl rfl)
  · exact corner _ _ (Or.inr rfl) (Or.inr rfl)

theorem wall_bound {n : ℕ} (N : ℕ) (h : HTable) (hh : ∀ e ∈ h, wallOK N e)
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x) (h0 : ∀ i, 0 ≤ x i)
    (i : Fin n) (theta : ℝ)
    (hu : (rad N (x i))^2 ≤ (B:ℝ)^2-4)
    (ht : 0 ≤ theta)
    (hs : 4 ≤ sqDist (rad N (x i)) (B:ℝ) (Real.cos theta)) :
    (angle (H h (b.lo i)):ℝ) ≤ theta :=
  Polar.wall_angle _ _ _ _ (bounds N b x hx h0 i).1 hu ht hs
    (wall_lookup N h hh (b.lo i))

def pairLowerFn {n : ℕ} (D' : ℤ → ℤ → ℤ) (b : Box n) (i j : Fin n) : ℤ :=
  min (min (D' (b.lo i) (b.lo j)) (D' (b.lo i) (b.hi j)))
      (min (D' (b.hi i) (b.lo j)) (D' (b.hi i) (b.hi j)))

theorem pair_bound_of_valid {n : ℕ} (N : ℕ) (D' : ℤ → ℤ → ℤ)
    (hd : ∀ i j, validAngle (radius N (max 0 i)) (radius N (max 0 j)) (angle (D' i j)))
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x) (h0 : ∀ i, 0 ≤ x i)
    (i j : Fin n) (theta : ℝ) (ht : 0 ≤ theta)
    (hs : 4 ≤ sqDist (rad N (x i)) (rad N (x j)) (Real.cos theta)) :
    (angle (pairLowerFn D' b i j):ℝ) ≤ theta := by
  have bi := bounds N b x hx h0 i
  have bj := bounds N b x hx h0 j
  have hmin (a c : ℤ) (ha : a = b.lo i ∨ a = b.hi i)
      (hc : c = b.lo j ∨ c = b.hi j) :
      pairLowerFn D' b i j ≤ D' a c := by
    rcases ha with rfl|rfl <;> rcases hc with rfl|rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have corner (a c : ℤ) (ha : a = b.lo i ∨ a = b.hi i)
      (hc : c = b.lo j ∨ c = b.hi j)
      (hsep : 4 ≤ sqDist (radius N (max 0 a):ℝ) (radius N (max 0 c):ℝ) (Real.cos theta)) :
      (angle (pairLowerFn D' b i j):ℝ) ≤ theta := by
    have hv := validAngle_sound _ _ _ theta (hd a c) ht hsep
    apply le_trans _ hv
    rw [ang_cast,ang_cast]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmin a c ha hc) (by norm_num)
  apply interval_angle _ _ _ _ _ _ theta _ bi.1 bi.2 bj.1 bj.2 hs
  · exact corner _ _ (Or.inl rfl) (Or.inl rfl)
  · exact corner _ _ (Or.inl rfl) (Or.inr rfl)
  · exact corner _ _ (Or.inr rfl) (Or.inl rfl)
  · exact corner _ _ (Or.inr rfl) (Or.inr rfl)

theorem wall_bound_of_valid {n : ℕ} (N : ℕ) (H' : ℤ → ℤ)
    (hh : ∀ i, validAngle (radius N (max 0 i)) B (angle (H' i)))
    (b : Box n) (x : Fin n → ℝ) (hx : InBox b x) (h0 : ∀ i, 0 ≤ x i)
    (i : Fin n) (theta : ℝ)
    (hu : (rad N (x i))^2 ≤ (B:ℝ)^2-4)
    (ht : 0 ≤ theta)
    (hs : 4 ≤ sqDist (rad N (x i)) (B:ℝ) (Real.cos theta)) :
    (angle (H' (b.lo i)):ℝ) ≤ theta :=
  Polar.wall_angle _ _ _ _ (bounds N b x hx h0 i).1 hu ht hs
    (hh (b.lo i))

#print axioms pair_bound
#print axioms wall_bound

end CirclePacking21.CoarseTable
