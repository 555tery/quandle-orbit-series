#!/usr/bin/env python3
"""Compose the 975 smaller root certificates and checked Full608.
No new geometric search, no assumption of localization counters.
"""
import sys,hashlib,json
from pathlib import Path
SHA='8a954368d46be19705d930aa045a5f24b4ceb9828b3da14814f09c2833840544'
def box(lo,hi):
    return '⟨!['+','.join(map(str,lo))+'],!['+','.join(map(str,hi))+']⟩'
def main():
    tr,d=map(Path,sys.argv[1:])
    assert hashlib.sha256(tr.read_bytes()).hexdigest()==SHA
    z=json.loads(tr.read_text());assert len(z['roots'])==976
    for i in range(4):
        s=json.loads((d/f'Small{i}Selection.json').read_text())
        assert s['root_count']==976 and s['original'] is None
        assert s['selected']==[j for j in range(i*244,(i+1)*244) if j!=608]
    lines=[f'import Small{i}TraceMerge\n' for i in range(4)]
    lines+=['import Assemble608\n',
      'open CirclePacking21.Global CirclePacking21.Chunk\n',
      'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n',
      'namespace CirclePacking21.FullRadial\n',
      'def target : Box 7 := '+box(*z['target'])+'\n',
      'def large : Box 7 := '+box(*z['roots'][608])+'\n',
      'def roots : List (Box 7) := large :: ('+
        ' ++ '.join(f'CirclePacking21.GeneratedSmall{i}.rootBoxes' for i in range(4))+')\n',
      '''theorem combine (u v : List (Box 7))
    (hu : ∀ b ∈ u, Covers CirclePacking21.Polar.Feasible target b)
    (hv : ∀ b ∈ v, Covers CirclePacking21.Polar.Feasible target b) :
    ∀ b ∈ u ++ v, Covers CirclePacking21.Polar.Feasible target b := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact hu b h
  · exact hv b h

theorem single_large : ∀ b ∈ [large], Covers CirclePacking21.Polar.Feasible target b := by
  intro b hb
  have he : b = large := List.mem_singleton.mp hb
  rw [he]
  exact CirclePacking21.Full608.localization

''']
    for i in range(4):
        p=f'CirclePacking21.GeneratedSmall{i}'
        lines.append(f'theorem small{i} : ∀ b ∈ {p}.rootBoxes, Covers CirclePacking21.Polar.Feasible target b := {p}.selected_checked _ (CirclePacking21.Polar.bridge {p}.alpha_cert)\n')
    lines+=['''theorem covers (b : Box 7) (hb : b ∈ roots) : Covers CirclePacking21.Polar.Feasible target b := by
  have h : b ∈ [large] ++ (CirclePacking21.GeneratedSmall0.rootBoxes ++
    CirclePacking21.GeneratedSmall1.rootBoxes ++ CirclePacking21.GeneratedSmall2.rootBoxes ++
    CirclePacking21.GeneratedSmall3.rootBoxes) := hb
  exact combine _ _ single_large (combine _ _ small0 (combine _ _ small1 (combine _ _ small2 small3))) b h
''']
    lines+=['theorem localization (x : Fin 7 → ℝ) (hx : CirclePacking21.Polar.Feasible x)\n',
      '    (hc : ∃ b ∈ roots, InBox b x) : InBox target x :=\n',
      '  all_roots _ target roots covers x hx hc\n',
      '#print axioms covers\n#print axioms localization\n',
      'end CirclePacking21.FullRadial\n']
    # Keep the exact original order for the final actual-radius proof.
    # Both equalities are checked in Lean, not inferred from archive metadata.
    lines.insert(0,'import CoverRoots\nimport CirclePacking21TablePilot\n')
    lines.insert(-1,'''def orderedRoots : List (Box 7) :=
  CirclePacking21.GeneratedSmall0.rootBoxes ++
  CirclePacking21.GeneratedSmall1.rootBoxes ++
  CirclePacking21.GeneratedSmall2.rootBoxes.take 120 ++
  [large] ++ CirclePacking21.GeneratedSmall2.rootBoxes.drop 120 ++
  CirclePacking21.GeneratedSmall3.rootBoxes

theorem archive_eq : CirclePacking21.OriginalCoverRoots.roots = orderedRoots := by
  decide +kernel

theorem target_eq : target = CirclePacking21.TablePilot.target := by
  decide +kernel

theorem covers_archive (b : Box 7) (hb : b ∈ CirclePacking21.OriginalCoverRoots.roots) :
    Covers CirclePacking21.Polar.Feasible CirclePacking21.TablePilot.target b := by
  rw [← target_eq]
  rw [archive_eq] at hb
  -- All coverage claims below are on generic lists; no concrete
  -- list is unfolded into a disjunction of hundreds of equalities.
  have htake : ∀ q ∈ CirclePacking21.GeneratedSmall2.rootBoxes.take 120,
      Covers CirclePacking21.Polar.Feasible target q := by
    intro q hq
    apply small2
    rw [← List.take_append_drop 120 CirclePacking21.GeneratedSmall2.rootBoxes]
    exact List.mem_append_left _ hq
  have hdrop : ∀ q ∈ CirclePacking21.GeneratedSmall2.rootBoxes.drop 120,
      Covers CirclePacking21.Polar.Feasible target q := by
    intro q hq
    apply small2
    rw [← List.take_append_drop 120 CirclePacking21.GeneratedSmall2.rootBoxes]
    exact List.mem_append_right _ hq
  exact combine _ _ small0 (combine _ _ small1 (combine _ _ htake
    (combine _ _ single_large (combine _ _ hdrop small3)))) b hb

#print axioms archive_eq
#print axioms target_eq
#print axioms covers_archive
''')
    (d/'AssembleRadial.lean').write_text(''.join(lines))
if __name__=='__main__':main()
