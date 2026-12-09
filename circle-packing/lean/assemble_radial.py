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
      'theorem covers (b : Box 7) (hb : b ∈ roots) : Covers CirclePacking21.Polar.Feasible target b := by\n',
      '  simp only [roots,List.mem_cons,List.mem_append] at hb\n',
      '  rcases hb with rfl | h | h | h | h\n',
      '  · exact CirclePacking21.Full608.localization\n']
    for i in range(4):
        p=f'CirclePacking21.GeneratedSmall{i}'
        lines.append(f'  · exact {p}.selected_checked _ (CirclePacking21.Polar.bridge {p}.alpha_cert) b h\n')
    lines+=['theorem localization (x : Fin 7 → ℝ) (hx : CirclePacking21.Polar.Feasible x)\n',
      '    (hc : ∃ b ∈ roots, InBox b x) : InBox target x :=\n',
      '  all_roots _ target roots covers x hx hc\n',
      '#print axioms covers\n#print axioms localization\n',
      'end CirclePacking21.FullRadial\n']
    (d/'AssembleRadial.lean').write_text(''.join(lines))
if __name__=='__main__':main()
