import CirclePacking21Table

/-! Angular localization of the 20 noncentral points in the archived
canonical order [7,8,0,9,10,1,11,12,2,13,14,3,15,16,4,17,18,5,19,6].
Only 25 undirected edges are needed for the selected shortest-bound
paths. The graph is checked from rational corner inequalities rather
than trusting the numerical Floyd closure.
-/
namespace CirclePacking21.AngularLocalization

open CirclePacking21.Global CirclePacking21.Trace CirclePacking21.Table
open CirclePacking21.Geometry CirclePacking21.Cosine
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def loN : Fin 20 → ℤ := ![425231747510000000000,425231747510000000000,228300599203733676048,425231747510000000000,425231747510000000000,231828574404727100621,425231747510000000000,425231747510000000000,240101147427690162337,425231747510000000000,425231747510000000000,231828574404727100622,425231747510000000000,425231747510000000000,228300599203733676048,425231747510000000000,425231747510000000000,226521680341961534764,425231747510000000000,226521680341961534764]
def hiN : Fin 20 → ℤ := ![425231747510000000000,425231747510000000000,228300601203733676048,425231747510000000000,425231747510000000000,231828576404727100621,425231747510000000000,425231747510000000000,240101149427690162337,425231747510000000000,425231747510000000000,231828576404727100622,425231747510000000000,425231747510000000000,228300601203733676048,425231747510000000000,425231747510000000000,226521682341961534764,425231747510000000000,226521682341961534764]
def rlo (i : Fin 20) : ℚ := loN i / 100000000000000000000
def rhi (i : Fin 20) : ℚ := hiN i / 100000000000000000000
def edges : List ((Fin 20 × Fin 20) × ℤ) := [
  ((0,1),4747784708900813),
  ((0,18),4747784708900813),
  ((0,19),730871601496089),
  ((1,3),4747784708900813),
  ((2,5),8992008230709126),
  ((2,19),9105696901687240),
  ((3,4),4747784708900813),
  ((4,6),4747784708900813),
  ((5,8),8745982527406492),
  ((6,7),4747784708900813),
  ((7,8),2373892281645840),
  ((7,9),4747784708900813),
  ((8,11),8745982527406492),
  ((9,10),4747784708900813),
  ((10,11),1624305384627384),
  ((10,12),4747784708900813),
  ((11,14),8992008230709126),
  ((12,13),4747784708900813),
  ((13,14),1120744177632591),
  ((13,15),4747784708900813),
  ((14,17),9105696901687240),
  ((15,16),4747784708900813),
  ((16,17),730871601496089),
  ((16,18),4747784708900813),
  ((17,19),9144477459458070)]

def validEdge (i j : Fin 20) (w : ℤ) : Prop :=
  validAngle (rlo i) (rlo j) (angle w) ∧
  validAngle (rlo i) (rhi j) (angle w) ∧
  validAngle (rhi i) (rlo j) (angle w) ∧
  validAngle (rhi i) (rhi j) (angle w)

theorem lo_nonneg (i : Fin 20) : 0 ≤ rlo i := by
  fin_cases i <;> norm_num [rlo,loN]

theorem hi_nonneg (i : Fin 20) : 0 ≤ rhi i := by
  fin_cases i <;> norm_num [rhi,hiN]

theorem zeroAngle (r s : ℚ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    validAngle r s (angle 0) := by
  refine ⟨hr,hs,?_,Or.inl ?_⟩ <;> norm_num [angle]

theorem edge_zero (i j : Fin 20) : validEdge i j 0 :=
  ⟨zeroAngle _ _ (lo_nonneg i) (lo_nonneg j),
   zeroAngle _ _ (lo_nonneg i) (hi_nonneg j),
   zeroAngle _ _ (hi_nonneg i) (lo_nonneg j),
   zeroAngle _ _ (hi_nonneg i) (hi_nonneg j)⟩

theorem checked_edges : ∀ e ∈ edges, validEdge e.1.1 e.1.2 e.2 := by
  intro e he
  simp only [edges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [validEdge,validAngle,rlo,rhi,loN,hiN,angle,S,poly38]

theorem validAngle_swap (r s a : ℚ) (h : validAngle r s a) : validAngle s r a := by
  obtain ⟨hr,hs,ha,hc⟩ := h
  refine ⟨hs,hr,ha,?_⟩
  rcases hc with hz | himp | ⟨hrp,hsp,hpi,hpol⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr ⟨hsp,hrp,hpi,by nlinarith⟩)

def d (i j : Fin 20) : ℤ := lookup edges (min i j,max i j)
def W : Weights 20 := fun i j =>
  if i = j then 0 else d i j - (if j < i then tau else 0)

theorem d_valid (i j : Fin 20) : validEdge i j (d i j) := by
  have h := lookup_sound (fun p w => validEdge p.1 p.2 w)
    edges (min i j,max i j) (edge_zero _ _) checked_edges
  change validEdge (min i j) (max i j) (d i j) at h
  rcases le_total i j with hij | hji
  · simpa [min_eq_left hij,max_eq_right hij] using h
  · rw [min_eq_right hji,max_eq_left hji] at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    exact ⟨validAngle_swap _ _ _ h₁,validAngle_swap _ _ _ h₃,
      validAngle_swap _ _ _ h₂,validAngle_swap _ _ _ h₄⟩

def rIn (r : Fin 20 → ℝ) : Prop :=
  ∀ i, (rlo i : ℝ) ≤ r i ∧ r i ≤ (rhi i : ℝ)

noncomputable def arc (t : Fin 20 → ℝ) (i j : Fin 20) : ℝ :=
  t j - t i + (if j < i then 2*Real.pi else 0)

/-- Necessary geometric conditions in this fixed cyclic ordering. -/
def Ordered (r t : Fin 20 → ℝ) : Prop :=
  rIn r ∧ t 0 = 0 ∧ ∀ i j, i ≠ j →
    0 ≤ arc t i j ∧ 4 ≤ sqDist (r i) (r j) (Real.cos (arc t i j))

theorem pair_bound (r t : Fin 20 → ℝ) (h : Ordered r t) (i j : Fin 20) (hij : i ≠ j) :
    (angle (d i j) : ℝ) ≤ arc t i j := by
  obtain ⟨hlo,hzero,hsep⟩ := h
  obtain ⟨hgap,hpair⟩ := hsep i j hij
  obtain ⟨h₁,h₂,h₃,h₄⟩ := d_valid i j
  exact corners_sound _ _ _ _ _ _ _ _ (hlo i).1 (hlo i).2 (hlo j).1 (hlo j).2
    hpair hgap _ _ _ _ rfl rfl rfl rfl h₁ h₂ h₃ h₄

theorem W_sound (r t : Fin 20 → ℝ) (h : Ordered r t) :
    Respects W (fun i => (10000000000000000 : ℝ)*t i) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp [W]
  · have hp := pair_bound r t h i j hij
    have hc : (angle (d i j) : ℝ) = (d i j : ℝ)/10000000000000000 := by
      norm_num [angle,S]
    rw [hc] at hp
    have hp' := (div_le_iff₀ (show (0:ℝ)<10000000000000000 by norm_num)).mp hp
    have ht : 2*Real.pi*10000000000000000 ≤ (tau : ℝ) := by
      norm_num [tau] at ⊢
      linarith [Real.pi_lt_d20]
    unfold W
    rw [if_neg hij]
    by_cases hj : j < i
    · rw [if_pos hj]
      push_cast
      rw [arc,if_pos hj] at hp'
      linarith
    · rw [if_neg hj]
      push_cast
      rw [arc,if_neg hj,add_zero] at hp'
      linarith

def lower : Fin 20 → ℤ := ![0,4747784708900813,8374824775302208,9495569417801626,14243354126702439,17366833006011334,18991138835603252,23738923544504065,26112815826149905,28486708253404878,33234492962305691,34858798353556397,37982277671206504,42730062380107317,43850806584265523,47477847089008130,52225631797908943,52956503485952763,56973416506809756,62100980945410833]
def upper : Fin 20 → ℤ := ![0,4747785233789756,8374825592923230,9495569942690569,14243354651591382,17366833823632356,18991139360492195,23738924069393008,26112816351038848,28486708784917143,33234493493817956,34858798878445340,37982278222621062,42730062931521875,43850807109154466,47477847700444804,52225632409345617,52956504010841706,58084068362895052,62100981470299776]
def lowerPath : Fin 20 → List (Fin 20) := ![[],
  [1],
  [1,3,4,6,7,8,11,14,17,19,2],
  [1,3],
  [1,3,4],
  [1,3,4,6,7,8,11,14,17,19,2,5],
  [1,3,4,6],
  [1,3,4,6,7],
  [1,3,4,6,7,8],
  [1,3,4,6,7,9],
  [1,3,4,6,7,9,10],
  [1,3,4,6,7,8,11],
  [1,3,4,6,7,9,10,12],
  [1,3,4,6,7,9,10,12,13],
  [1,3,4,6,7,8,11,14],
  [1,3,4,6,7,9,10,12,13,15],
  [1,3,4,6,7,9,10,12,13,15,16],
  [1,3,4,6,7,8,11,14,17],
  [1,3,4,6,7,9,10,12,13,15,16,18],
  [1,3,4,6,7,8,11,14,17,19]]
def upperPath : Fin 20 → List (Fin 20) := ![[],
  [3,4,6,7,8,11,14,17,19,0],
  [5,8,11,14,17,19,0],
  [4,6,7,8,11,14,17,19,0],
  [6,7,8,11,14,17,19,0],
  [8,11,14,17,19,0],
  [7,8,11,14,17,19,0],
  [8,11,14,17,19,0],
  [11,14,17,19,0],
  [10,11,14,17,19,0],
  [11,14,17,19,0],
  [14,17,19,0],
  [13,14,17,19,0],
  [14,17,19,0],
  [17,19,0],
  [16,17,19,0],
  [17,19,0],
  [19,0],
  [0],
  [0]]

theorem lower_path_check (i : Fin 20) :
    endpoint 0 (lowerPath i) = i ∧ weight W 0 (lowerPath i) = lower i := by
  fin_cases i <;> decide

theorem upper_path_check (i : Fin 20) :
    endpoint i (upperPath i) = 0 ∧ weight W i (upperPath i) = -upper i := by
  fin_cases i <;> decide

theorem angle_localization (r t : Fin 20 → ℝ) (h : Ordered r t) (i : Fin 20) :
    (lower i : ℝ) ≤ 10000000000000000*t i ∧
    10000000000000000*t i ≤ (upper i : ℝ) := by
  have hw := W_sound r t h
  have hL := weight_le W _ hw 0 (lowerPath i)
  have hU := weight_le W _ hw i (upperPath i)
  rw [(lower_path_check i).1,(lower_path_check i).2] at hL
  rw [(upper_path_check i).1,(upper_path_check i).2] at hU
  push_cast at hU
  rw [h.2.1,mul_zero,sub_zero] at hL
  rw [h.2.1,mul_zero,zero_sub] at hU
  exact ⟨hL,by linarith⟩

/-- The isolated outer vertex (position 18) is intentionally not
needed in the 19-center framework. -/
theorem width_check (i : Fin 20) (hi : i ≠ 18) :
    upper i - lower i ≤ 817621022 := by
  fin_cases i <;> first | contradiction | decide

#print axioms angle_localization

end CirclePacking21.AngularLocalization
