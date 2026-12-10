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

/-- Check rational angle rows using kernel reduction of bounded batches.
The proof depends on the actual row values, not on external counters. -/
def wallRowsOK (N : ℕ) (h : HTable) : Bool :=
  h.all (fun e => decide (wallOK N e))

def pairRowsOK (N : ℕ) (d : DTable) : Bool :=
  d.all (fun e => decide (pairOK N e))

theorem wallRows_sound (N : ℕ) (h : HTable) (hc : wallRowsOK N h = true) :
    ∀ e ∈ h, wallOK N e := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hc e he)

theorem pairRows_sound (N : ℕ) (d : DTable) (hc : pairRowsOK N d = true) :
    ∀ e ∈ d, pairOK N e := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hc e he)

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

#print axioms pair_bound
#print axioms wall_bound

end CirclePacking21.CoarseTable
