#!/usr/bin/env python3
"""Generate independently checkable modules for the original terminal cover.

Only serialize the supplied trace and its checkpoints. No geometric search
runs here. A prefix result is explicitly conditional on its initial stack;
only a complete trace with an empty final stack yields root coverage.
"""
import argparse
import json
from pathlib import Path
from generate_pruning_pilot import generate

def update(stack,event):
    kind,*args=event
    assert stack
    lo,hi=stack.pop()
    if kind in ('reject','terminal'):
        return (lo,hi) if kind=='terminal' else None
    if kind=='split':
        i,cut=args
        l=lo[:];u=hi[:];l[i]=cut;u[i]=cut
        stack.extend([(l,hi[:]),(lo[:],u)])
    elif kind in ('shaveLo','tighten'):
        i,cut,*_=args;lo[i]=cut;stack.append((lo,hi))
    elif kind=='shaveHi':
        i,cut,*_=args;hi[i]=cut;stack.append((lo,hi))
    elif kind=='origin':
        i=args[0];lo[i]=hi[i]=0;stack.append((lo,hi))
    else:
        raise ValueError(event)
    return None

def merge(out,name,a,b,n,N):
    # The two child checkpoint definitions must be definitionally equal;
    # Lean checks the actual endpoints, not a hash or reported counter.
    text=f"""import {a}
import {b}
open CirclePacking21.Global
open CirclePacking21.NecessaryGeometry
namespace CirclePacking21.{name}
def gapWord := CirclePacking21.{a}.gapWord
def streamStack0 := CirclePacking21.{a}.streamStack0
def streamStack1 := CirclePacking21.{b}.streamStack1
def streamTerminals0 := CirclePacking21.{a}.streamTerminals0 ++ CirclePacking21.{b}.streamTerminals0
theorem checked_word_segment
    (hp : ∃ d ∈ streamStack0, CirclePacking21.Replay.HasPoint (WordFeasible {N} gapWord) d) :
    (∃ d ∈ streamStack1, CirclePacking21.Replay.HasPoint (WordFeasible {N} gapWord) d) ∨
      (∃ d ∈ streamTerminals0, ∃ x, InBox d x ∧ WordFeasible {N} gapWord x ∧
        (∃ i : Fin {n}, x i = 0)) := by
  rcases CirclePacking21.{a}.checked_word_segment hp with hn | ht
  · rcases CirclePacking21.{b}.checked_word_segment hn with hn' | ht'
    · exact Or.inl hn'
    · obtain ⟨d,hd,x,hx,hp',hz⟩ := ht'
      exact Or.inr ⟨d,List.mem_append_right _ hd,x,hx,hp',hz⟩
  · obtain ⟨d,hd,x,hx,hp',hz⟩ := ht
    exact Or.inr ⟨d,List.mem_append_left _ hd,x,hx,hp',hz⟩
#print axioms checked_word_segment
end CirclePacking21.{name}
"""
    (out/(name+'.lean')).write_text(text)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path);p.add_argument('trace',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--events',type=int,default=64)
    p.add_argument('--limit',type=int,default=0,help='number of segments; zero means complete trace')
    p.add_argument('--group',type=int,default=8,help='adjacent proof segments per compiled Lean module')
    args=p.parse_args()
    assert args.events>0 and args.limit>=0 and args.group>0
    data=json.loads(args.trace.read_text());assert data['cover'] and data.get('original_cover')
    n=len(data['c']);N=data['grid'];assert n==8 and N==1024
    out=args.out;out.mkdir(parents=True,exist_ok=False)
    stack=[([0]*n,[N]*n)];terms=[];names=[];order=[]
    events=data['trace'];total=(len(events)+args.events-1)//args.events
    meta={k:v for k,v in data.items() if k not in ('trace','terminals')}
    tmp=out/'segment.json'
    for j,start in enumerate(range(0,len(events),args.events)):
        if args.limit and j>=args.limit:break
        segment=events[start:start+args.events]
        initial=[[lo[:],hi[:]] for lo,hi in stack]
        accepted=[]
        for ev in segment:
            t=update(stack,ev)
            if t is not None:accepted.append(t)
        terms.extend(accepted)
        payload=dict(meta,trace=segment,terminals=accepted,initial_stack=initial)
        tmp.write_text(json.dumps(payload,separators=(',',':')))
        name=f'CoverPart{j:06d}'
        generate(args.root,tmp,out/(name+'.lean'),namespace=name,
                 stream_nodes=args.events,cover_smoke=True,cover_chunk=0)
        assert 'theorem checked_word_segment' in (out/(name+'.lean')).read_text(), 'missing geometric proof'
        names.append(name);order.append(name)
        print('generated part',j+1,'of',total,'events',len(segment),'terminals',len(accepted),flush=True)
    tmp.unlink()
    complete=len(names)==total
    if complete:
        assert not stack
        assert [[l,u] for l,u in terms]==data['terminals']
    # Importing Mathlib afresh for each 64-event segment is unnecessary.
    # Keep separate decide proofs, but compile adjacent segments together.
    # Each group's root still exposes precisely its first and last stack.
    groups=[];order=[]
    for offset in range(0,len(names),args.group):
        parts=names[offset:offset+args.group]
        if len(parts)==1:
            groups.append(parts[0]);order.append(parts[0]);continue
        files=parts[:];active=parts[:];lev=0;g=offset//args.group
        while len(active)>1:
            nxt=[]
            for i in range(0,len(active),2):
                if i+1==len(active):
                    nxt.append(active[i]);continue
                name=f'CoverGroup{g:06d}' if len(active)==2 else f'CoverInside{g:06d}_{lev:03d}_{i//2:06d}'
                merge(out,name,active[i],active[i+1],n,N)
                files.append(name);nxt.append(name)
            active=nxt;lev+=1
        top=active[0]
        bodies=[]
        for name in files:
            f=out/(name+'.lean')
            bodies.append('\n'.join(line for line in f.read_text().splitlines() if not line.startswith('import ')))
        (out/(top+'.lean')).write_text('import CirclePacking21NecessaryGeometry\nimport CirclePacking21ReplayRules\nimport CirclePacking21CoarseTable\n'+'\n\n'.join(bodies)+'\n')
        for name in files:
            if name!=top:(out/(name+'.lean')).unlink()
        groups.append(top);order.append(top)
    names=groups
    level=0
    while len(names)>1:
        nxt=[]
        for i in range(0,len(names),2):
            if i+1==len(names):
                nxt.append(names[i]);continue
            name=f'CoverMerge{level:03d}_{i//2:06d}'
            merge(out,name,names[i],names[i+1],n,N)
            order.append(name);nxt.append(name)
        names=nxt;level+=1
    top=names[0]
    if complete:
        name='CompleteCover'
        src=f"""import {top}
open CirclePacking21.Global CirclePacking21.NecessaryGeometry
namespace CirclePacking21.CompleteCover
open CirclePacking21.{top}
theorem root_coverage (r : Fin {n} → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ (CirclePacking21.Table.q:ℝ))
    (hp : PhysicalWordFeasible gapWord r) :
    ∃ d ∈ streamTerminals0, ∃ x, InBox d x ∧ WordFeasible {N} gapWord x ∧
      (∃ i : Fin {n}, x i = 0) := by
  have hroot : CirclePacking21.Replay.HasPoint (WordFeasible {N} gapWord)
      (initialBox {n} {N}) :=
    ⟨gridPoint {N} r,gridPoint_in {N} (by decide) r hr,
      (word_grid_iff {N} (by decide) gapWord r).mpr hp⟩
  have hinit : streamStack0 = [initialBox {n} {N}] := by decide +kernel
  have hfinal : streamStack1 = [] := by decide +kernel
  have h : ∃ d ∈ streamStack0, CirclePacking21.Replay.HasPoint (WordFeasible {N} gapWord) d :=
    ⟨initialBox {n} {N},by rw [hinit];simp,hroot⟩
  rcases checked_word_segment h with ⟨d,hd,_⟩ | ht
  · rw [hfinal] at hd
    simp at hd
  · exact ht
#print axioms root_coverage
end CirclePacking21.CompleteCover
"""
        (out/(name+'.lean')).write_text(src);order.append(name)
    (out/'build-order.txt').write_text('\n'.join(order)+'\n')
    (out/'summary.json').write_text(json.dumps(dict(complete=complete,segments_generated=min(total,args.limit or total),segments_total=total,
        terminals=len(terms),group_size=args.group,top=top),indent=2)+'\n')
    print('generated',len(order),'modules, complete trace:',complete,'terminal boxes:',len(terms),flush=True)
if __name__=='__main__':
    main()
