#!/usr/bin/env python3
"""Read successful shard artifacts without running Lean again.

The output distinguishes verified but possibly disconnected segments from
a contiguous prefix and from a prefix actually joined in Lean. A missing
or malformed artifact is not counted. This is a progress ledger, never
a substitute for the checked theorem.
"""
import argparse
import json
from pathlib import Path

def main():
    p=argparse.ArgumentParser()
    p.add_argument('artifacts',type=Path,help='downloaded checked-shard-* directories')
    p.add_argument('--trace',type=Path,required=True)
    p.add_argument('--assembly',type=Path)
    p.add_argument('--verification',type=Path,help='verification.json from the join job')
    p.add_argument('--environment',required=True)
    p.add_argument('--events-per-segment',type=int,default=64)
    a=p.parse_args()
    trace=json.loads(a.trace.read_text())
    total_events=len(trace['trace'])
    step=a.events_per_segment
    assert total_events>0 and step>0
    total_segments=(total_events+step-1)//step
    intervals=[];ignored=[];reused=0;modules=0
    for d in sorted(a.artifacts.glob('checked-shard-*')):
        try:
            m=json.loads((d/'summary.json').read_text())
            v=json.loads((d/'verification.json').read_text())
            order=(d/'build-order.txt').read_text().splitlines()
            rows=v['modules']
            assert v['environment_key']==a.environment
            assert len(rows)==len(order)==len(set(order))
            assert set(order)=={r['module'] for r in rows}
            assert m['top'] in order and all((d/(n+'.olean')).is_file() and
                (d/(n+'.lean')).is_file() for n in order)
            start=m['first_segment'];count=m['segments_generated']
            assert m['segments_total']==total_segments
            assert start==int(d.name.removeprefix('checked-shard-'))
            assert isinstance(start,int) and isinstance(count,int)
            assert 0<=start<start+count<=total_segments
            intervals.append((start,start+count))
            reused+=sum(r.get('reused',False) for r in rows)
            modules+=len(rows)
        except (OSError,ValueError,KeyError,TypeError,AssertionError) as e:
            ignored.append(dict(shard=d.name,reason=str(e) or 'invalid metadata'))
    merged=[]
    for lo,hi in sorted(intervals):
        if merged and lo<=merged[-1][1]:merged[-1]=(merged[-1][0],max(hi,merged[-1][1]))
        else:merged.append((lo,hi))
    gaps=[];pos=0
    for lo,hi in merged:
        if lo>pos:gaps.append((pos,lo))
        pos=hi
    if pos<total_segments:gaps.append((pos,total_segments))
    def event_range(lo,hi):return [min(lo*step,total_events),min(hi*step,total_events)]
    certified=sum(b-a for a,b in (event_range(lo,hi) for lo,hi in merged))
    prefix=merged[0][1] if merged and merged[0][0]==0 else 0
    joined=0
    if a.assembly and a.verification:
        m=json.loads(a.assembly.read_text());v=json.loads(a.verification.read_text())
        names={r['module'] for r in v['modules']}
        assert m['total']==total_segments and 0<=m['segments']<=prefix
        # The existence of the assembled source alone is not enough.
        assert m['top'] in names or (m['full'] and 'CompleteCover' in names)
        if m['full']:assert 'CompleteCover' in names
        joined=min(m['segments']*step,total_events)
    print(json.dumps(dict(total_events=total_events,verified_events=certified,
        contiguous_events=min(prefix*step,total_events),joined_events=joined,
        verified_ranges=[event_range(*r) for r in merged],
        missing_ranges=[event_range(*r) for r in gaps],
        verified_shards=len(intervals),modules=modules,reused_modules=reused,
        ignored=ignored),indent=2))

if __name__=='__main__':main()
