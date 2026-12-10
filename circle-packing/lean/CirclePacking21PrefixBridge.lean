import CirclePacking21PrefixBounds

/-! The original 21-disk pruning uses at most thirteen core centers.
The four additional certified prefix bounds can therefore be plugged
in independently of the archived integer replay. -/
namespace CirclePacking21.PrefixBounds

open LeapsInBounds LeapsInBounds.CircleInCircle

def LargePrefixBounds : Prop :=
  ∀ k : ℕ, 10 ≤ k → k ≤ 13 → LowerBound k (1+(lowRad k:ℝ))

theorem large_of_four
    (h10 : LowerBound 10 (1+(28130:ℝ)/10000))
    (h11 : LowerBound 11 (1+(29238:ℝ)/10000))
    (h12 : LowerBound 12 (1+(30296:ℝ)/10000))
    (h13 : LowerBound 13 (1+(32360:ℝ)/10000)) : LargePrefixBounds := by
  intro k hlo hhi
  interval_cases k <;> norm_num [lowRad] at * <;> assumption

theorem certified_thirteen (h : LargePrefixBounds) (k : ℕ)
    (h1 : 1 ≤ k) (h13 : k ≤ 13) : LowerBound k (1+(lowRad k:ℝ)) := by
  by_cases hk : k ≤ 9
  · exact certified k h1 hk
  · exact h k (by omega) h13

#print axioms large_of_four
#print axioms certified_thirteen

end CirclePacking21.PrefixBounds
