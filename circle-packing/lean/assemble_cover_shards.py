#!/usr/bin/env python3
"""Join checked shards from a single pinned original-cover CI run.

Each input directory contains source, compiled .olean modules and the
successful checker report. The new joins are themselves checked in Lean.
Coverage of every event index is required before emitting the final
root theorem. Metadata is only a scheduling aid, never a proof premise.
"""
import argparse
import json
from pathlib import Path
import shutil
from generate_original_cover_modules import merge,write_complete

def main():
    p=argparse.ArgumentParser()
    p.add_argument('shards',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--partial',action='store_true')
    a=p.parse_args()
    out=a.out;out.mkdir(parents=True,exist_ok=False)
    items=[]
    for d in a.shards.iterdir():
        if not d.is_dir():continue
        meta=json.loads((d/'summary.json').read_text())
        report=json.loads((d/'verification.json').read_text())
        order=(d/'build-order.txt').read_text().splitlines()
        assert set(order)=={r['module'] for r in report['modules']}
        assert meta['top'] in order
        for name in order:
            for ext in ('.lean','.olean'):
                f=d/(name+ext);dest=out/f.name
                assert f.is_file()
                if dest.exists():
                    # Only the common radial roots module may be shared.
                    assert name=='CoverRoots'
                    if ext=='.lean':assert dest.read_bytes()==f.read_bytes()
                else:shutil.copy2(f,dest)
        items.append(meta)
    assert items
    items.sort(key=lambda x:x['first_segment'])
    total=items[0]['segments_total'];pos=0
    for m in items:
        assert m['segments_total']==total and m['first_segment']==pos
        pos+=m['segments_generated']
    assert pos<=total
    if not a.partial:assert pos==total
    names=[m['top'] for m in items]
    assert len(names)==len(set(names))
    order=[];level=0
    while len(names)>1:
        nxt=[]
        for i in range(0,len(names),2):
            if i+1==len(names):nxt.append(names[i]);continue
            name=f'FinalCoverMerge{level:03d}_{i//2:06d}'
            merge(out,name,names[i],names[i+1],8,1024)
            order.append(name);nxt.append(name)
        names=nxt;level+=1
    if not a.partial:order.append(write_complete(out,names[0],8,1024))
    assert order,'at least two partial shards required'
    (out/'build-order.txt').write_text('\n'.join(order)+'\n')
    (out/'assembly.json').write_text(json.dumps(dict(segments=pos,total=total,
        full=not a.partial,top=names[0],shards=len(items)),indent=2)+'\n')
    print('Joining',len(items),'shards;',pos,'of',total,'segments; full:',not a.partial)
if __name__=='__main__':main()
