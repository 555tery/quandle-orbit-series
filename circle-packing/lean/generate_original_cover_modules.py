#!/usr/bin/env python3
"""Generate independently checkable modules for the original terminal cover.

Only serialize the supplied trace and its checkpoints. No geometric search
runs here. A prefix result is explicitly conditional on its initial stack;
only a complete trace with an empty final stack yields root coverage.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from generate_pruning_pilot import generate,angle_source,load_table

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


def box(lo,hi):
    v=lambda a:'!['+','.join(map(str,a))+']'
    return '⟨'+v(lo)+','+v(hi)+'⟩'

def write_roots(root,out):
    raw=np.load(root/'upper_cover'/'unique_core_boxes.npy',allow_pickle=False)
    assert raw.shape==(976,2,7)
    roots=raw.tolist()
    factor=2**25
    literal='['+','.join(box([factor*i for i in lo],[factor*i for i in hi]) for lo,hi in roots)+']'
    src=f"""import CirclePacking21NecessaryGeometry
open CirclePacking21.Global
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CirclePacking21.OriginalCoverRoots
def roots : List (Box 7) := {literal}
theorem roots_count : roots.length = 976 := by decide
def Localized : Prop :=
  ∃ y : Fin 7 → ℝ, CirclePacking21.Polar.Feasible y ∧ ∃ b ∈ roots, InBox b y
end CirclePacking21.OriginalCoverRoots
"""
    (out/'CoverRoots.lean').write_text(src)
    return roots

def make_linker(c,roots):
    k=len(c);assert k==8
    C=[[sum(c[(i+t)%k] for t in range((j-i)%k)) for j in range(k)] for i in range(k)]
    word=[1,2,2,2,2,2,2]
    expected=[[sum(word[(i+t)%7] for t in range((j-i)%7)) for j in range(7)] for i in range(7)]
    maps=[]
    for zero in range(8):
        keep=[i for i in range(8) if i!=zero]
        for rev in (False,True):
            order=keep[::-1] if rev else keep
            for shift in range(7):
                e=order[shift:]+order[:shift]
                if all((C[e[j]][e[i]] if rev else C[e[i]][e[j]])==expected[i][j]
                       for i in range(7) for j in range(7)):
                    maps.append((zero,e,rev))
    index={tuple(lo+hi):j for j,(lo,hi) in enumerate(roots)}
    def link(lo,hi):
        for zero,e,rev in maps:
            if lo[zero]!=0 or hi[zero]!=0:continue
            a=[lo[i] for i in e];b=[hi[i] for i in e]
            j=index.get(tuple(a+b))
            if j is None:
                j=next((t for t,(u,v) in enumerate(roots)
                        if all(u[i]<=a[i]<=b[i]<=v[i] for i in range(7))),None)
            if j is not None:
                return '⟨'+str(zero)+',!['+','.join(map(str,e))+'],'+str(rev).lower()+',⟨'+str(j)+',by decide +kernel⟩⟩'
        raise ValueError(('missing archived radial root',lo,hi))
    return link

def add_fine_segment(out,name,accepted,link):
    f=out/(name+'.lean')
    links='['+','.join(link(lo,hi) for lo,hi in reversed(accepted))+']'
    src=f"""import CoverRoots
"""+f.read_text()
    src+=f"""
namespace CirclePacking21.{name}
open CirclePacking21.Global CirclePacking21.NecessaryGeometry
open CirclePacking21.NecessaryGeometry.TerminalTransfer
open CirclePacking21.OriginalCoverRoots
def radialLinks : List (Link roots) := {links}
theorem radialLinks_checked : linksOK params roots streamTerminals0 radialLinks = true := by decide +kernel
theorem checked_fine_segment
    (hp : ∃ d ∈ streamStack0, CirclePacking21.Replay.HasPoint (WordFeasible 1024 gapWord) d) :
    (∃ d ∈ streamStack1, CirclePacking21.Replay.HasPoint (WordFeasible 1024 gapWord) d) ∨ Localized := by
  rcases checked_word_segment hp with hn | ht
  · exact Or.inl hn
  · obtain ⟨d,hd,x,hx,hp',_⟩ := ht
    obtain ⟨l,hl⟩ := links_sound params roots streamTerminals0 radialLinks radialLinks_checked d hd
    have hf := (word_feasible_iff 1024 gapWord params profile_checked x).mp hp'
    have hb := (link_sound params roots d l x hl hx).2.1
    exact Or.inr ⟨projectedPoint x l.core,projected_feasible params roots d l x hl hf,
      roots.get l.target,List.get_mem _ _,hb⟩
#print axioms checked_fine_segment
end CirclePacking21.{name}
"""
    f.write_text(src)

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
open CirclePacking21.OriginalCoverRoots
theorem checked_fine_segment
    (hp : ∃ d ∈ streamStack0, CirclePacking21.Replay.HasPoint (WordFeasible {N} gapWord) d) :
    (∃ d ∈ streamStack1, CirclePacking21.Replay.HasPoint (WordFeasible {N} gapWord) d) ∨ Localized := by
  rcases CirclePacking21.{a}.checked_fine_segment hp with hn | hf
  · exact CirclePacking21.{b}.checked_fine_segment hn
  · exact Or.inr hf
#print axioms checked_fine_segment
end CirclePacking21.{name}
"""
    (out/(name+'.lean')).write_text(text)

def write_complete(out,top,n,N):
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
theorem fine_root_coverage (r : Fin {n} → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ (CirclePacking21.Table.q:ℝ))
    (hp : PhysicalWordFeasible gapWord r) :
    CirclePacking21.OriginalCoverRoots.Localized := by
  have hroot : CirclePacking21.Replay.HasPoint (WordFeasible {N} gapWord)
      (initialBox {n} {N}) :=
    ⟨gridPoint {N} r,gridPoint_in {N} (by decide) r hr,
      (word_grid_iff {N} (by decide) gapWord r).mpr hp⟩
  have hinit : streamStack0 = [initialBox {n} {N}] := by decide +kernel
  have hfinal : streamStack1 = [] := by decide +kernel
  have h : ∃ d ∈ streamStack0, CirclePacking21.Replay.HasPoint (WordFeasible {N} gapWord) d :=
    ⟨initialBox {n} {N},by rw [hinit];simp,hroot⟩
  rcases checked_fine_segment h with ⟨d,hd,_⟩ | ht
  · rw [hfinal] at hd
    simp at hd
  · exact ht
#print axioms fine_root_coverage
end CirclePacking21.CompleteCover
"""
    (out/(name+'.lean')).write_text(src);return name

def main():
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path);p.add_argument('trace',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--events',type=int,default=64)
    p.add_argument('--limit',type=int,default=0,help='number of segments; zero means complete trace')
    p.add_argument('--group',type=int,default=8,help='adjacent proof segments per compiled Lean module')
    p.add_argument('--start',default='0',help='first segment index, or terminal for the first terminal-bearing segment')
    p.add_argument('--word-tag',default='',help='unique module and namespace prefix for this surviving gap word')
    args=p.parse_args()
    assert args.events>0 and args.limit>=0 and args.group>0
    data=json.loads(args.trace.read_text());assert data['cover'] and data.get('original_cover')
    n=len(data['c']);N=data['grid'];assert n==8 and N==1024
    out=args.out;out.mkdir(parents=True,exist_ok=False)
    roots=write_roots(args.root,out);link=make_linker(data['c'],roots)
    stack=[([0]*n,[N]*n)];terms=[];names=[];order=[];rowsets={}
    table=load_table((args.root/data.get('table','bounds.npz')).resolve())
    events=data['trace'];total=(len(events)+args.events-1)//args.events
    first=next(i for i,e in enumerate(events) if e[0]=='terminal')//args.events if args.start=='terminal' else int(args.start)
    assert 0<=first<total
    for ev in events[:first*args.events]:update(stack,ev)
    # A nonzero start is a conditional segment benchmark, not root coverage.
    meta={k:v for k,v in data.items() if k not in ('trace','terminals')}
    tmp=out/'segment.json'
    for j,start in enumerate(range(first*args.events,len(events),args.events),start=first):
        if args.limit and j-first>=args.limit:break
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
        rowsets[name]=generate(args.root,tmp,out/(name+'.lean'),namespace=name,
                 stream_nodes=args.events,cover_smoke=True,cover_chunk=0)
        assert 'theorem checked_word_segment' in (out/(name+'.lean')).read_text(), 'missing geometric proof'
        add_fine_segment(out,name,accepted,link)
        names.append(name);order.append(name)
        print('generated part',j+1,'of',total,'events',len(segment),'terminals',len(accepted),flush=True)
    tmp.unlink()
    complete=first==0 and len(names)==total
    if complete:
        assert not stack
        assert [[l,u] for l,u in terms]==data['terminals']
    # Importing Mathlib afresh for each 64-event segment is unnecessary.
    # Keep separate decide proofs, but compile adjacent segments together.
    # Each group's root still exposes precisely its first and last stack.
    groups=[];order=['CoverRoots'];row_sum=0;row_unique=0
    for offset in range(0,len(names),args.group):
        parts=names[offset:offset+args.group]
        local_count=sum(len(rowsets[p][0])+len(rowsets[p][1]) for p in parts)
        row_sum+=local_count
        if len(parts)==1:
            row_unique+=local_count
            groups.append(parts[0]);order.append(parts[0]);continue
        files=parts[:];active=parts[:];lev=0;g=first+offset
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
        hu=set().union(*(rowsets[p][0] for p in parts))
        du=set().union(*(rowsets[p][1] for p in parts))
        row_unique+=len(hu)+len(du)
        ns=f'CirclePacking21.CoverAngles{g:06d}'
        shared=angle_source(N,table['H'],table['D'],hu,du)
        bodies=['set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace '+ns+'\n'+shared+'\nend '+ns]
        for name in files:
            f=out/(name+'.lean')
            src=f.read_text()
            if name in parts:
                # Reuse the same checked table definitions in every
                # segment; all witness queries are in their union.
                marker='namespace CirclePacking21.'+name+'\n'
                begin=src.index(marker)+len(marker)
                end=src.index('def counts :',begin)
                src=src[:begin]+'open '+ns+'\n'+src[end:]
            bodies.append('\n'.join(line for line in src.splitlines() if not line.startswith('import ')))
        print('group',g,'row checks',local_count,'->',len(hu)+len(du),flush=True)
        (out/(top+'.lean')).write_text('import CoverRoots\nimport CirclePacking21NecessaryGeometry\nimport CirclePacking21ReplayRules\nimport CirclePacking21CoarseTable\n'+'\n\n'.join(bodies)+'\n')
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
            name=f'CoverMerge{first:06d}_{level:03d}_{i//2:06d}'
            merge(out,name,names[i],names[i+1],n,N)
            order.append(name);nxt.append(name)
        names=nxt;level+=1
    top=names[0]
    if complete:order.append(write_complete(out,top,n,N))
    if args.word_tag:
        # Distinct surviving gap words must coexist in one Lean import DAG.
        # All generated Cover* names except the common root module are
        # namespaced by word. Rename references as well as file names.
        import re
        assert re.fullmatch(r'[A-Z][A-Za-z0-9_]*',args.word_tag)
        pattern=re.compile(r'\bCover(?:Part|Group|Inside|Merge|Angles)[A-Za-z0-9_]+\b|\bCompleteCover\b')
        def rename(s):
            return pattern.sub(lambda m:args.word_tag+m.group(),s)
        for f in sorted(out.glob('*.lean')):
            source=f.read_text()
            target=out/(rename(f.stem)+'.lean')
            if target!=f:
                assert not target.exists(),target
                f.unlink()
            target.write_text(rename(source))
        order=[rename(x) for x in order]
        top=rename(top)
    (out/'build-order.txt').write_text('\n'.join(order)+'\n')
    (out/'summary.json').write_text(json.dumps(dict(complete=complete,segments_generated=min(total-first,args.limit or total),segments_total=total,first_segment=first,gap_word=data['c'],word_tag=args.word_tag,
        terminals=len(terms),group_size=args.group,top=top,row_checks_before_sharing=row_sum,row_checks_after_sharing=row_unique),indent=2)+'\n')
    print('generated',len(order),'modules, complete trace:',complete,'terminal boxes:',len(terms),flush=True)
if __name__=='__main__':
    main()
