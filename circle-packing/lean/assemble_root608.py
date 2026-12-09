#!/usr/bin/env python3
"""Compose independently checked root-608 shard theorems in Lean."""
import json,sys
from pathlib import Path
def box(lo,hi):
    return '⟨!['+','.join(map(str,lo))+'],!['+','.join(map(str,hi))+']⟩'
def main():
    directory=Path(sys.argv[1])
    sel=[json.loads(f.read_text()) for f in sorted(directory.glob('R608S*Selection.json'))]
    assert len(sel)==16
    names={s['prefix'] for s in sel}
    assert names=={'R608S'+str(i) for i in range(16)}
    original=sel[0]['original']
    manifest=json.loads((directory/'R608S0Manifest.json').read_text())
    n=len(manifest)
    assert n==330
    owner={}
    for s in sel:
        assert s['original']==original and s['root_count']==n
        assert json.loads((directory/(s['prefix']+'Manifest.json')).read_text())==manifest
        for k in s['selected']:
            assert k not in owner
            owner[k]=s['prefix']
    assert set(owner)==set(range(n))
    ns=lambda p:'CirclePacking21.Generated'+p
    base=ns('R608S0')
    lines=['import '+p+'TraceMerge\n' for p in sorted(names)]
    lines+=['import R608S0TraceFrontier\n',
            'open CirclePacking21.Global CirclePacking21.Chunk\n',
            'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n',
            'namespace CirclePacking21.Full608\n',
            'theorem localization : Covers CirclePacking21.Polar.Feasible '+base+'.target '+box(*original)+' := by\n',
            '  apply '+base+'.frontier_cover\n',
            '  intro i\n  fin_cases i\n']
    for k in range(n):
        p=ns(owner[k])
        lines.append('  · exact '+p+'.root'+str(k)+' _ (CirclePacking21.Polar.bridge '+p+'.alpha_cert)\n')
    lines+=['#print axioms localization\n','end CirclePacking21.Full608\n']
    (directory/'Assemble608.lean').write_text(''.join(lines))
if __name__=='__main__':main()
