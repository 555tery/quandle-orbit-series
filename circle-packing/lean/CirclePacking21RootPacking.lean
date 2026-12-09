import CirclePacking21DataBridge
import CirclePacking21OriginalUpper

/-! Feasibility of the exact root, using a rational unit direction for
the isolated outer center and strict inactive-pair margins. -/
namespace CirclePacking21.RootPacking

noncomputable section

open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.LocalVector CirclePacking21.DataBridge

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def refX (i : Fin 21) : ℝ := (originalWitnessCoords i).1 / 100000000000000000000
def refY (i : Fin 21) : ℝ := (originalWitnessCoords i).2 / 100000000000000000000
def dirX : ℝ := 9262605975/10737394025
def dirY : ℝ := -5431000000/10737394025

theorem dir_unit : dirX^2+dirY^2 = 1 := by norm_num [dirX,dirY]
theorem dirX_abs : |dirX| ≤ 1 := by norm_num [dirX]
theorem dirY_abs : |dirY| ≤ 1 := by norm_num [dirY]

def px (z : V) (i : Fin 21) : ℝ :=
  if h : i.val < 19 then coord z ⟨i.val,h⟩ 0
  else if i.val = 19 then z 36*dirX else 0
def py (z : V) (i : Fin 21) : ℝ :=
  if h : i.val < 19 then coord z ⟨i.val,h⟩ 1
  else if i.val = 19 then z 36*dirY else 0

def active (i j : Fin 21) : Prop :=
  ∃ k : Fin 26,
    (i.val = (contacts k).1.val ∧ j.val = (contacts k).2.val) ∨
    (j.val = (contacts k).1.val ∧ i.val = (contacts k).2.val)

instance (i j : Fin 21) : Decidable (active i j) := by
  unfold active
  infer_instance

theorem inactive_margin (i j : Fin 21) (hne : i ≠ j) (hn : ¬ active i j) :
    9*(100000000000000000000 : ℤ)^2 ≤
      2*((originalWitnessCoords i).1-(originalWitnessCoords j).1)^2+
      2*((originalWitnessCoords i).2-(originalWitnessCoords j).2)^2 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | (exfalso; apply hn; decide) | decide

theorem ref_margin (i j : Fin 21) (hne : i ≠ j) (hn : ¬ active i j) :
    (9:ℝ)/2 ≤ (refX i-refX j)^2+(refY i-refY j)^2 := by
  have h : (9:ℝ)*100000000000000000000^2 ≤
    2*(((originalWitnessCoords i).1 : ℝ)-(originalWitnessCoords j).1)^2+
    2*(((originalWitnessCoords i).2 : ℝ)-(originalWitnessCoords j).2)^2 := by
    exact_mod_cast inactive_margin i j hne hn
  unfold refX refY
  rw [← sub_div,← sub_div,div_pow,div_pow,← add_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 100000000000000000000^2)).2
  linarith

theorem ref_abs (i : Fin 21) : |refX i| ≤ 5 ∧ |refY i| ≤ 5 := by
  fin_cases i <;> norm_num [refX,refY,originalWitnessCoords]

theorem inner_ref (i : Fin 21) (hi : i.val < 7) : (refX i)^2+(refY i)^2 ≤ 9 := by
  fin_cases i <;> norm_num at hi <;> norm_num [refX,refY,originalWitnessCoords]

theorem px_diff (z c : V) (i : Fin 21) : |px z i-px c i| ≤ ‖z-c‖ := by
  unfold px
  split
  · exact coord_diff_le _ _ _ _
  · split
    · rw [show z 36*dirX-c 36*dirX = (z 36-c 36)*dirX by ring,abs_mul]
      calc
        _ ≤ ‖z-c‖*1 := mul_le_mul (b_diff_le z c) dirX_abs (abs_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    · simp [norm_nonneg]

theorem py_diff (z c : V) (i : Fin 21) : |py z i-py c i| ≤ ‖z-c‖ := by
  unfold py
  split
  · exact coord_diff_le _ _ _ _
  · split
    · rw [show z 36*dirY-c 36*dirY = (z 36-c 36)*dirY by ring,abs_mul]
      calc
        _ ≤ ‖z-c‖*1 := mul_le_mul (b_diff_le z c) dirY_abs (abs_nonneg _) (norm_nonneg _)
        _ = _ := by ring
    · simp [norm_nonneg]

theorem center_reference (i : Fin 21) :
    |px c i-refX i| ≤ 1/100000 ∧ |py c i-refY i| ≤ 1/100000 := by
  fin_cases i <;>
    norm_num [px,py,coord,index,c,Data.xN,Data.D,dirX,dirY,refX,refY,originalWitnessCoords]

theorem root_reference (z : V) (hz : z ∈ Metric.closedBall c (1/10^18)) (i : Fin 21) :
    |px z i-refX i| ≤ 1/10000 ∧ |py z i-refY i| ≤ 1/10000 := by
  have h : ‖z-c‖ ≤ 1/10^18 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
  have hx := (abs_sub_le (px z i) (px c i) (refX i)).trans
    (add_le_add ((px_diff z c i).trans h) (center_reference i).1)
  have hy := (abs_sub_le (py z i) (py c i) (refY i)).trans
    (add_le_add ((py_diff z c i).trans h) (center_reference i).2)
  constructor <;> linarith

theorem square_stability (x y : ℝ) (hy : |y| ≤ 10) (h : |x-y| ≤ 1/5000) :
    |x^2-y^2| ≤ 1/100 := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring,abs_mul]
  have hs : |x+y| ≤ 21 := by
    rw [show x+y = (x-y)+(y+y) by ring]
    have ht := abs_add_le (x-y) (y+y)
    have hy' := abs_add_le y y
    linarith
  have hh := mul_le_mul h hs (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/5000)
  linarith

theorem inactive_sep (z : V) (hz : z ∈ Metric.closedBall c (1/10^18))
    (i j : Fin 21) (hne : i ≠ j) (hn : ¬ active i j) :
    4 ≤ (px z i-px z j)^2+(py z i-py z j)^2 := by
  have hi := root_reference z hz i
  have hj := root_reference z hz j
  have hx : |(px z i-px z j)-(refX i-refX j)| ≤ 1/5000 := by
    rw [show px z i-px z j-(refX i-refX j) =
      (px z i-refX i)-(px z j-refX j) by ring]
    have h := abs_sub_le (px z i-refX i) 0 (px z j-refX j)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [hi.1,hj.1]
  have hy : |(py z i-py z j)-(refY i-refY j)| ≤ 1/5000 := by
    rw [show py z i-py z j-(refY i-refY j) =
      (py z i-refY i)-(py z j-refY j) by ring]
    have h := abs_sub_le (py z i-refY i) 0 (py z j-refY j)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [hi.2,hj.2]
  have hx0 : |refX i-refX j| ≤ 10 := by
    have h := abs_sub_le (refX i) 0 (refX j)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [(ref_abs i).1,(ref_abs j).1]
  have hy0 : |refY i-refY j| ≤ 10 := by
    have h := abs_sub_le (refY i) 0 (refY j)
    simp only [sub_zero,zero_sub,abs_neg] at h
    linarith [(ref_abs i).2,(ref_abs j).2]
  have h1 := (abs_le.mp (square_stability _ _ hx0 hx)).1
  have h2 := (abs_le.mp (square_stability _ _ hy0 hy)).1
  linarith [ref_margin i j hne hn]

theorem active_sep (z : V) (hz : F z = 0) (i j : Fin 21) (ha : active i j) :
    4 ≤ (px z i-px z j)^2+(py z i-py z j)^2 := by
  obtain ⟨k,hk⟩ := ha
  let l : Fin 37 := ⟨k.val,k.isLt.trans (by decide)⟩
  have hf := congrFun hz l
  have hlt : l.val < 26 := k.isLt
  change residual (decode z) l = 0 at hf
  simp only [residual,dif_pos hlt,gap,decode,l] at hf
  rcases hk with ⟨hi,hj⟩ | ⟨hj,hi⟩
  · have h₁ : i.val < 19 := by rw [hi]; exact (contacts k).1.isLt
    have h₂ : j.val < 19 := by rw [hj]; exact (contacts k).2.isLt
    have ei : (⟨i.val,h₁⟩ : Fin 19) = (contacts k).1 := Fin.ext hi
    have ej : (⟨j.val,h₂⟩ : Fin 19) = (contacts k).2 := Fin.ext hj
    simp only [px,py,dif_pos h₁,dif_pos h₂,ei,ej]
    linarith
  · have h₁ : j.val < 19 := by rw [hj]; exact (contacts k).1.isLt
    have h₂ : i.val < 19 := by rw [hi]; exact (contacts k).2.isLt
    have ej : (⟨j.val,h₁⟩ : Fin 19) = (contacts k).1 := Fin.ext hj
    have ei : (⟨i.val,h₂⟩ : Fin 19) = (contacts k).2 := Fin.ext hi
    simp only [px,py,dif_pos h₁,dif_pos h₂,ei,ej]
    nlinarith

theorem cap (z : V) (hz : z ∈ Metric.closedBall c (1/10^18)) (hf : F z = 0)
    (i : Fin 21) : (px z i)^2+(py z i)^2 ≤ (z 36)^2 := by
  have hb : 4 < z 36 := by linarith [(root_radius_interval z hz).1]
  by_cases hcore : i.val < 7
  · have he := root_reference z hz i
    have hx := square_stability (px z i) (refX i) ((ref_abs i).1.trans (by norm_num))
      (he.1.trans (by norm_num))
    have hy := square_stability (py z i) (refY i) ((ref_abs i).2.trans (by norm_num))
      (he.2.trans (by norm_num))
    have hb2 : 16 ≤ (z 36)^2 := by nlinarith
    linarith [(abs_le.mp hx).2,(abs_le.mp hy).2,inner_ref i hcore]
  · by_cases h7 : i.val = 7
    · have hi : i = 7 := Fin.ext h7
      subst i
      simp [px,py,coord,index]
    · by_cases h19 : i.val < 19
      · let l : Fin 37 := ⟨i.val-8+26,by omega⟩
        have hl : ¬ l.val < 26 := by dsimp [l]; omega
        have hp : wallIndex l = (⟨i.val,h19⟩ : Fin 19) := by
          apply Fin.ext
          change (i.val-8+26)-26+8 = i.val
          omega
        have he := congrFun hf l
        change residual (decode z) l = 0 at he
        simp only [residual,dif_neg hl,hp,normSq,decode] at he
        simp only [px,py,dif_pos h19]
        linarith
      · by_cases he : i.val = 19
        · simp only [px,py,dif_neg h19,if_pos he]
          calc
            _ = (z 36)^2*(dirX^2+dirY^2) := by ring
            _ ≤ _ := by rw [dir_unit,mul_one] <;> exact le_rfl
        · simp [px,py,h19,he,sq_nonneg]

noncomputable def centers (z : V) (i : Fin 21) : Plane := !₂[px z i,py z i]

theorem exact_root_packing (z : V) (hz : z ∈ Metric.closedBall c (1/10^18))
    (hf : F z = 0) : IsPacking (1+z 36) (centers z) := by
  apply packing_of_coordinates (by linarith [(root_radius_interval z hz).1])
  · intro i
    change (px z i)^2+(py z i)^2 ≤ (1+z 36-1)^2
    simpa only [add_sub_cancel_left] using cap z hz hf i
  · intro i j hne
    change 4 ≤ (px z i-px z j)^2+(py z i-py z j)^2
    by_cases ha : active i j
    · exact active_sep z hf i j ha
    · exact inactive_sep z hz i j hne ha

#print axioms exact_root_packing

end

end CirclePacking21.RootPacking
