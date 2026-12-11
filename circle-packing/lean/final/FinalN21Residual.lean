import CirclePacking21Integration
import Small14Complete
import AssembleRadial
import VerifiedFamilyM8
import VerifiedFamilyM9
import VerifiedFamilyM10
import VerifiedFamilyM11
import VerifiedFamilyM12
import VerifiedFamilyM13
import JoinActualCover
import ActualS1CoverMerge000000_000_000000
import ActualS2CoverMerge000000_000_000000

/-! Final reduction using already checked certificates, not archive counters.
The two remaining hypotheses refer only to the exact residual classes and
the pending boxes after the certified actual-radius prefixes. -/
namespace CirclePacking21.FinalResidual

open LeapsInBounds LeapsInBounds.CircleInCircle
open CirclePacking21.LocalVector CirclePacking21.DataBridge
open CirclePacking21.RootPacking CirclePacking21.Global
open CirclePacking21.Integration
open CirclePacking21.Integration.ActualReplay

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def coveredFor : ℕ → List (List ℕ)
  | 8 => VerifiedFamilyM8.coveredWords
  | 9 => VerifiedFamilyM9.coveredWords
  | 10 => VerifiedFamilyM10.coveredWords
  | 11 => VerifiedFamilyM11.coveredWords
  | 12 => VerifiedFamilyM12.coveredWords
  | 13 => VerifiedFamilyM13.coveredWords
  | _ => []

def remainingFor (m k : ℕ) : List (List ℕ) :=
  (Composition.canonicalWords k m).filter fun w =>
    decide (w ∉ coveredFor m ∧ (m ≠ 13 ∨ w ∉ survivors21))

def RemainingExclusions : Prop :=
  ∀ m k : ℕ, 8 ≤ m → m ≤ 13 → 8 ≤ k → k ≤ 13 → m+k = 21 →
    ∀ w ∈ remainingFor m k, NecessaryGeometry.PhysicalExclusion k w

theorem covered_sound (m k : ℕ) (hm1 : 8 ≤ m) (hm2 : m ≤ 13)
    (hmk : m+k = 21) (w : List ℕ) (hw : w ∈ coveredFor m) :
    NecessaryGeometry.PhysicalExclusion k w := by
  have hk : k = 21-m := by omega
  subst k
  interval_cases m <;> first
    | exact VerifiedFamilyM8.covered w hw
    | exact VerifiedFamilyM9.covered w hw
    | exact VerifiedFamilyM10.covered w hw
    | exact VerifiedFamilyM11.covered w hw
    | exact VerifiedFamilyM12.covered w hw
    | exact VerifiedFamilyM13.covered w hw

theorem exclusions_of_remaining (h : RemainingExclusions) :
    ∀ m k : ℕ, 8 ≤ m → m ≤ 13 → 8 ≤ k → k ≤ 13 → m+k = 21 →
      ∀ w ∈ Composition.canonicalWords k m,
        (m ≠ 13 ∨ w ∉ survivors21) → NecessaryGeometry.PhysicalExclusion k w := by
  intro m k hm1 hm2 hk1 hk2 hmk w hw hs
  by_cases hc : w ∈ coveredFor m
  · exact covered_sound m k hm1 hm2 hmk w hc
  · apply h m k hm1 hm2 hk1 hk2 hmk w
    exact List.mem_filter.mpr ⟨hw,by simp [hc,hs]⟩

abbrev initial := NecessaryGeometry.initialBox 8 1024

def Pending (d : List ℕ) (hd : wordRankOK d) (b : ℝ)
    (stack : List (Box 8)) : Prop :=
  ∃ q ∈ stack, CirclePacking21.Replay.HasPoint
    (Feasible 1024 d b (wordEquiv d hd)) q

def Localized (b : ℝ) : Prop :=
  ∃ y : Fin 7 → ℝ, FineWitness b y ∧ Polar.Feasible y ∧
    ∃ q ∈ OriginalCoverRoots.roots, InBox q y

def remainingStack (d : List ℕ) : List (Box 8) :=
  if d = JoinedActualCover.gapWord then JoinedActualCover.lastStack
  else if d = S1CoverMerge000000_000_000000.gapWord then
    S1CoverMerge000000_000_000000.streamStack1
  else if d = S2CoverMerge000000_000_000000.gapWord then
    S2CoverMerge000000_000_000000.streamStack1
  else [initial]

def RemainingSurvivors : Prop :=
  ∀ d ∈ survivors21, ∀ hd : wordRankOK d, ∀ b : ℝ, 2 ≤ b →
    Pending d hd b (remainingStack d) → Localized b

theorem survivor_prefix (d : List ℕ) (hd : wordRankOK d)
    (b : ℝ) (hb : 2 ≤ b) (x : Fin 8 → ℝ)
    (hx : InBox initial x) (hp : Feasible 1024 d b (wordEquiv d hd) x) :
    Localized b ∨ Pending d hd b (remainingStack d) := by
  by_cases h0 : d = JoinedActualCover.gapWord
  · subst d
    have hinit : JoinedActualCover.firstStack = [initial] := by decide +kernel
    have h : JoinedActualCover.Pending b JoinedActualCover.firstStack :=
      ⟨initial,by rw [hinit]; simp,x,hx,hp⟩
    rcases JoinedActualCover.prefix_coverage b hb h with hn | hf
    · right
      rw [remainingStack,if_pos rfl]
      exact hn
    · exact Or.inl hf
  by_cases h1 : d = S1CoverMerge000000_000_000000.gapWord
  · subst d
    have hinit : S1CoverMerge000000_000_000000.streamStack0 = [initial] := by decide +kernel
    have h : Pending _ hd b S1CoverMerge000000_000_000000.streamStack0 :=
      ⟨initial,by rw [hinit]; simp,x,hx,hp⟩
    rcases ActualS1CoverMerge000000_000_000000.checked_actual_fine_segment b hb h with hn | hf
    · right
      rw [remainingStack,if_neg h0,if_pos rfl]
      exact hn
    · exact Or.inl hf
  by_cases h2 : d = S2CoverMerge000000_000_000000.gapWord
  · subst d
    have hinit : S2CoverMerge000000_000_000000.streamStack0 = [initial] := by decide +kernel
    have h : Pending _ hd b S2CoverMerge000000_000_000000.streamStack0 :=
      ⟨initial,by rw [hinit]; simp,x,hx,hp⟩
    rcases ActualS2CoverMerge000000_000_000000.checked_actual_fine_segment b hb h with hn | hf
    · right
      rw [remainingStack,if_neg h0,if_neg h1,if_pos rfl]
      exact hn
    · exact Or.inl hf
  right
  exact ⟨initial,by simp [remainingStack,h0,h1,h2],x,hx,hp⟩

/-- All other hypotheses of the original integration theorem are now
instantiated by verified proof artifacts. Only these two residual
obligations remain. This is intentionally not an unconditional result. -/
theorem exact_optimum_of_remaining
    (hex : RemainingExclusions) (hcover : RemainingSurvivors) :
    ∃ z : V, F z = 0 ∧
      IsPacking (1+z 36) (centers z) ∧ LowerBound 21 (1+z 36) ∧
      (5252317475 : ℝ)/1000000000 < 1+z 36 ∧
      1+z 36 < (52523174751 : ℝ)/10000000000 := by
  apply exact_optimum_of_certificates Small14Complete.lower_fourteen
    survivors21 OriginalCoverRoots.roots (exclusions_of_remaining hex)
    survivors21_ranks ?_ FullRadial.covers_archive
  intro d hmem hd b hb x hx hp
  rcases survivor_prefix d hd b hb x hx hp with hf | hn
  · exact hf
  · exact hcover d hmem hd b hb hn

#print axioms covered_sound
#print axioms exclusions_of_remaining
#print axioms survivor_prefix
#print axioms exact_optimum_of_remaining

end CirclePacking21.FinalResidual
