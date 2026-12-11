#!/usr/bin/env python3
"""Join previously kernel-checked N14 proof modules, not search counters.

Expected shards: radial classes in ranges of 32 and mask codes in ranges
of 1024. The join theorem checks exact manifest equality and proves
coverage of each code by its independently checked interval.
"""
from pathlib import Path
import argparse
import json
import shutil

def main():
    p=argparse.ArgumentParser()
    p.add_argument('shards',type=Path);p.add_argument('out',type=Path)
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
    radial=[f'Small14Batch_{i:05d}' for i in range(0,385,32)]
    masks=[f'Mask14Coverage_{i:05d}' for i in range(0,16384,1024)]
    seen=set()
    for d in sorted(a.shards.iterdir()):
        if not d.is_dir():continue
        order=(d/'build-order.txt').read_text().splitlines()
        report=json.loads((d/'verification.json').read_text())
        assert set(order)=={r['module'] for r in report['modules']}
        for n in order:
            assert n not in seen,n
            seen.add(n)
            for ext in ('.lean','.olean'):
                shutil.copy2(d/(n+ext),a.out/(n+ext))
    assert set(radial+masks)<=seen
    out=['import '+n for n in radial+masks]
    out+=['open LeapsInBounds LeapsInBounds.CircleInCircle',
          'open CirclePacking21.Global CirclePacking21.Replay CirclePacking21.SmallReplay',
          'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
          'namespace Small14Complete',
          'def manifest : List ℕ := '+' ++ '.join(n+'.masks' for n in radial),
          'theorem manifest_checked : manifest = canonical14 := by decide +kernel',
          'theorem exclusions (m : ℕ) (hm : m ∈ canonical14) : ¬ HasPoint (Feasible 1000) (root14 (walls14 m)) := by',
          '  rw [← manifest_checked] at hm', 
          '  have combine (u v : List ℕ)',
          '      (hu : ∀ k ∈ u, ¬ HasPoint (Feasible 1000) (root14 (walls14 k)))',
          '      (hv : ∀ k ∈ v, ¬ HasPoint (Feasible 1000) (root14 (walls14 k))) :',
          '      ∀ k ∈ u ++ v, ¬ HasPoint (Feasible 1000) (root14 (walls14 k)) := by',
          '    intro k hk',
          '    rcases List.mem_append.mp hk with h | h',
          '    · exact hu k h',
          '    · exact hv k h']
    # Lean's ++ is right-associative; match the manifest without
    # asking the elaborator to prove List.append_assoc by reduction.
    expr=radial[-1]+'.excluded'
    for n in reversed(radial[:-1]):
        expr='(combine _ _ '+n+'.excluded '+expr+')'
    out+=['  exact '+expr+' m hm']
    out+=['theorem coverage (m : ℕ) (hm : m < 16384) : maskCoverage14 m := by']
    for i,n in enumerate(masks):
        base=i*1024;end=base+1024
        if i==len(masks)-1:out.append(f'  exact {n}.covers m (by omega) hm')
        else:out += [f'  by_cases h{i} : m < {end}',f'  · exact {n}.covers m (by omega) h{i}']
    out+=['theorem lower_fourteen : LowerBound 14 (1+(3312:ℝ)/1000) :=',
          '  lower14_of_canonical walls14_surjective coverage exclusions',
          '#print axioms lower_fourteen','end Small14Complete']
    (a.out/'Small14Complete.lean').write_text('\n'.join(out)+'\n')
    (a.out/'build-order.txt').write_text('Small14Complete\n')
    print('Proof join:',len(radial),'radial shards;',len(masks),'mask shards')
if __name__=='__main__':main()
