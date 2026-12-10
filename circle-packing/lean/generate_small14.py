#!/usr/bin/env python3
"""Propose 14-disk layer exclusions; Lean checks the emitted streams.

Floating-point acos is used only to propose angle bounds. Each proposed
edge is also checked with exact integers here, independently of Lean.
An exhausted budget is an error, never a proof.
"""
import argparse
import functools
import math
import json
from pathlib import Path

N=14
D=1000
S=10**8
TAU=628318531
DEN=math.factorial(38)*S**38
COEFF=[(-1)**k*(DEN//(math.factorial(2*k)*S**(2*k))) for k in range(20)]

def rotated(mask,a,rev):
    return sum(((mask>>((a-i if rev else a+i)%N))&1)<<i for i in range(N))

def canonical_masks():
    return [m for m in range(1<<N) if 7<=m.bit_count()<=10
            and all(m<=rotated(m,a,rev) for a in range(N) for rev in (False,True))]

@functools.lru_cache(None)
def valid(r,s,a):
    if min(r,s,a)<0:return False
    if a==0 or r+s<2*D:return True
    if min(r,s)==0 or a>314159265:return False
    p=0
    for v in reversed(COEFF):p=p*a*a+v
    return (r*r+s*s-4*D*D)*DEN<=2*r*s*p

@functools.lru_cache(None)
def angle(r,s):
    if r+s<2*D:return 314159265
    if min(r,s)==0 or abs(r-s)>=2*D:return 0
    a=max(0,int(S*math.acos(max(-1,min(1,(r*r+s*s-4*D*D)/(2*r*s)))))-2)
    while not valid(r,s,a):a-=1
    return a

def rule(lo,hi):
    w=[[0]*N for _ in range(N)]
    for i in range(N):
        for j in range(i+1,N):
            if hi[i]+hi[j]<2*D:return ('pair',i,j)
            a=min(angle(r,s) for r in (lo[i],hi[i]) for s in (lo[j],hi[j]))
            w[i][j]=a
            w[j][i]=a-TAU
    v=[0]*N;pred=[-1]*N
    for _ in range(N):
        last=-1
        for i in range(N):
            for j in range(N):
                if v[i]+w[i][j]>v[j]:
                    v[j]=v[i]+w[i][j];pred[j]=i;last=j
        if last<0:return None
    for _ in range(N):last=pred[last]
    cycle=[last];i=pred[last]
    while i!=last and len(cycle)<=N:
        cycle.append(i);i=pred[i]
    if i!=last:return None
    cycle.reverse();cycle.append(cycle[0])
    if sum(w[i][j] for i,j in zip(cycle,cycle[1:]))<=0:return None
    path=[]
    for i,j in zip(cycle,cycle[1:]):
        a=w[i][j]+(TAU if j<i else 0)
        assert all(valid(r,s,a) for r in (lo[i],hi[i]) for s in (lo[j],hi[j]))
        path.append((j,a))
    return ('cycle',cycle[0],path)

def export(mask,budget):
    lo=tuple(3312 if mask>>i&1 else 0 for i in range(N))
    hi=tuple(3312 if mask>>i&1 else 2105 for i in range(N))
    stack=[(lo,hi)];events=[]
    while stack:
        if len(events)>=budget:raise RuntimeError(f'budget exhausted for {mask}')
        l,h=stack.pop()
        r=rule(l,h)
        if r:
            events.append(('reject',r));continue
        i=max(range(N),key=lambda j:h[j]-l[j])
        if h[i]-l[i]<=1:raise RuntimeError(f'unresolved box for {mask}: {l,h}')
        cut=(l[i]+h[i])//2
        hl=h[:i]+(cut,)+h[i+1:];lr=l[:i]+(cut,)+l[i+1:]
        stack.extend([(lr,h),(l,hl)])
        events.append(('split',i,cut))
    return (lo,hi),events

def fmt_event(e):
    if e[0]=='split':return f'.split {e[1]} {e[2]}'
    r=e[1]
    if r[0]=='pair':return f'.reject (.pair {r[1]} {r[2]})'
    return f'.reject (.cycle {r[1]} ['+','.join(f'({j},{a})' for j,a in r[2])+'])'

def box(b):
    return '⟨!['+','.join(map(str,b[0]))+'],!['+','.join(map(str,b[1]))+']⟩'

def stack_term(bs):return '['+','.join(map(box,bs))+']'

def module(mask,root,events,size):
    name=f'Small14_{mask:05d}'
    out=['import CirclePacking21SmallReplay','open CirclePacking21.Global CirclePacking21.Replay CirclePacking21.SmallReplay',
         'set_option maxHeartbeats 0','set_option maxRecDepth 100000',f'namespace {name}',
         'def stack0 : List (Box 14) := [root14 (walls14 '+str(mask)+')]']
    bs=[root];chunks=0
    for a in range(0,len(events),size):
        chunk=events[a:a+size]
        for e in chunk:
            l,h=bs.pop(0)
            if e[0]=='split':
                i,c=e[1:]
                bs[0:0]=[(l,h[:i]+(c,)+h[i+1:]),(l[:i]+(c,)+l[i+1:],h)]
        k=chunks;chunks+=1
        out += [f'def events{k} : List (Event 14 (Rule 14)) := ['+',\n'.join(map(fmt_event,chunk))+']',
                f'def stack{k+1} : List (Box 14) := '+stack_term(bs),
                f'theorem checked{k} : runEvents (reject 1000) (fun _ _ => false) (fun _ => false) (fun _ _ _ _ => false) events{k} stack{k} = some stack{k+1} := by decide +kernel']
    assert not bs
    out += [f'theorem excluded : ¬ HasPoint (Feasible 1000) (root14 (walls14 {mask})) := by',
            '  intro hp','  have h0 : ∃ b ∈ stack0, HasPoint (Feasible 1000) b := ⟨_,by simp [stack0],hp⟩']
    for k in range(chunks):
        out.append(f'  have h{k+1} := stream_exclusion 1000 events{k} stack{k} stack{k+1} checked{k} h{k}')
    out += [f'  simpa [stack{chunks}] using h{chunks}','#print axioms excluded',f'end {name}']
    return name,'\n'.join(out)+'\n'

def main():
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path);p.add_argument('--start',type=int,default=0)
    p.add_argument('--limit',type=int,default=385);p.add_argument('--chunk',type=int,default=32)
    p.add_argument('--budget',type=int,default=100000)
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
    masks=canonical_masks()
    assert len(masks)==385
    selected=masks[a.start:a.start+a.limit];assert selected
    names=[];stats=[]
    for m in selected:
        root,ev=export(m,a.budget);name,src=module(m,root,ev,a.chunk)
        (a.out/(name+'.lean')).write_text(src);names.append(name)
        stats.append({'mask':m,'events':len(ev)})
    # A finite manifest equality, rather than a reported count, will
    # connect the complete set of checked modules to canonical14.
    out=['import '+name for name in names]
    batch=f'Small14Batch_{a.start:05d}'
    out += ['open CirclePacking21.Global CirclePacking21.Replay CirclePacking21.SmallReplay',
            f'namespace {batch}',
            'def masks : List ℕ := ['+','.join(map(str,selected))+']',
            'theorem excluded (m : ℕ) (hm : m ∈ masks) : ¬ HasPoint (Feasible 1000) (root14 (walls14 m)) := by',
            '  simp only [masks,List.mem_cons,List.not_mem_nil,or_false] at hm',
            '  rcases hm with '+' | '.join(['rfl']*len(names))]
    out += ['  · exact '+name+'.excluded' for name in names]
    if selected==masks:out += ['theorem complete : masks = canonical14 := by decide +kernel']
    out += ['#print axioms excluded',f'end {batch}']
    (a.out/(batch+'.lean')).write_text('\n'.join(out)+'\n');names.append(batch)
    (a.out/'build-order.txt').write_text('\n'.join(names)+'\n')
    (a.out/'summary.json').write_text(json.dumps({'classes':len(selected),'events':sum(x['events'] for x in stats),'rows':stats},indent=2))
    print('classes',len(selected),'events',sum(x['events'] for x in stats))

if __name__=='__main__':main()
