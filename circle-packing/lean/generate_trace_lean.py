#!/usr/bin/env python3
"""Convert pinned explicit trace to independent Lean proof chunks.

Run: python3 generate_trace_lean.py trace.json output --roots 0,1
Full: omit --roots. Each source contains only concrete values and proofs.
Compile with lake env lean -o ... after making imports available.
No native_decide, external proof oracle, or unchecked success counter.
"""
import argparse,hashlib,json,re
from pathlib import Path
from dataclasses import dataclass
SHA='8a954368d46be19705d930aa045a5f24b4ceb9828b3da14814f09c2833840544'
@dataclass
class Node:
    lo:tuple
    hi:tuple
    tag:list
    left:object=None
    right:object=None
    size:int=1
def arr(xs): return '!['+','.join(map(str,xs))+']'
def box(lo,hi):return '⟨'+arr(lo)+','+arr(hi)+'⟩'
def tree(n):
    if n.tag[0]==0:return '.inside'
    if n.tag[0]==2:
        p=n.tag[1:];return '.cycle '+str(p[0])+' ['+','.join(map(str,p[1:]))+']'
    return '.split '+str(n.tag[1])+' '+str(n.tag[2])+' ('+tree(n.left)+') ('+tree(n.right)+')'
def used(n,h,d):
    if n.tag[0]==3:
        used(n.left,h,d);used(n.right,h,d)
    elif n.tag[0]==2:
        for i,j in zip(n.tag[1:],n.tag[2:]):
            h.update([n.lo[i],n.lo[j]])
            d.update(tuple(sorted((x,y))) for x in [n.lo[i],n.hi[i]] for y in [n.lo[j],n.hi[j]])
def main():
    p=argparse.ArgumentParser();p.add_argument('trace',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--roots',help='comma-separated zero-based indices');p.add_argument('--limit',type=int,default=127);p.add_argument('--frontier-root',type=int);p.add_argument('--frontier-max',type=int,default=4095);p.add_argument('--shards',type=int);p.add_argument('--shard-index',type=int);p.add_argument('--prefix',default='');a=p.parse_args()
    assert hashlib.sha256(a.trace.read_bytes()).hexdigest()==SHA
    assert a.limit>=1
    z=json.loads(a.trace.read_text());t=iter(z['trace']); H=dict(z['H']);D={(i,j):w for i,j,w in z['D']}
    def parse(lo,hi):
        tag=next(t);n=Node(tuple(lo),tuple(hi),tag)
        if tag[0]==3:
            i,m=tag[1:];assert lo[i]<m<hi[i];u=list(hi);l=list(lo);l[i]=u[i]=m
            n.left=parse(lo,u);n.right=parse(l,hi);n.size+=n.left.size+n.right.size
        else:assert tag[0] in [0,2]
        return n
    roots=[parse(*r) for r in z['roots']];assert next(t,None) is None
    # Partition the exceptionally large root into a certified frontier.
    # A selected root index now denotes a frontier index in this mode.
    frontier_merges=[]
    frontier_original=None
    if a.frontier_root is not None:
        assert 0<=a.frontier_root<len(roots) and a.frontier_max>=1
        frontier_original=roots[a.frontier_root]
        frontier=[]
        def partition(n):
            if n.size<=a.frontier_max:
                i=len(frontier);frontier.append(n);return ('leaf',i)
            left=partition(n.left);right=partition(n.right)
            i=len(frontier_merges);frontier_merges.append((n,left,right));return ('merge',i)
        frontier_top=partition(frontier_original)
        assert sum(n.size for n in frontier)+len(frontier_merges)==frontier_original.size
        roots=frontier
        print('frontier',len(roots),'merges',len(frontier_merges),'nodes',frontier_original.size,
              'maximum',max(n.size for n in roots))
    selected=list(range(len(roots))) if a.roots is None else list(map(int,a.roots.split(',')))
    if a.shards is not None:
        assert a.roots is None and 0<=a.shard_index<a.shards<=len(roots)
        groups=[[] for _ in range(a.shards)];loads=[0]*a.shards
        for i in sorted(range(len(roots)),key=lambda i:(-roots[i].size,i)):
            k=min(range(a.shards),key=lambda k:(loads[k],k))
            groups[k].append(i);loads[k]+=roots[i].size
        selected=sorted(groups[a.shard_index])
        print('shard loads',loads)
    assert selected and len(set(selected))==len(selected) and all(0<=i<len(roots) for i in selected)
    a.out.mkdir(parents=True,exist_ok=True)
    chunks=[];merges=[];hkeys=set();dkeys=set()
    def plan(n):
        if n.size<=a.limit:
            k=len(chunks);h=set();d=set();used(n,h,d);hkeys.update(h);dkeys.update(d);chunks.append((n,sorted(h),sorted(d)));return 'c'+str(k)
        l=plan(n.left);r=plan(n.right);name='m'+str(len(merges));merges.append((name,n,l,r));return name
    names={i:plan(roots[i]) for i in selected}
    hi={v:i for i,v in enumerate(sorted(hkeys))};di={v:i for i,v in enumerate(sorted(dkeys))}
    pre='import CirclePacking21Chunk\n\nopen CirclePacking21.Global CirclePacking21.Trace CirclePacking21.Table CirclePacking21.Chunk\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace CirclePacking21.Generated\n'
    # Certify table rows once in small modules, not once per use in a leaf.
    rows=[('h'+str(hi[x]),f'({x},{H[x]})','wallOK') for x in sorted(hkeys)]+[('d'+str(di[x,y]),f'(({x},{y}),{D[x,y]})','pairOK') for x,y in sorted(dkeys)]
    tablemods=[]
    for k in range(0,len(rows),64):
        name='TraceRows'+str(k//64);tablemods.append(name)
        lines=[pre]+[f'theorem {nm} : {pred} {entry} := by norm_num [wallOK, pairOK, validAngle, radius, B, q, grid, angle, S, CirclePacking21.Cosine.poly38]\n' for nm,entry,pred in rows[k:k+64]]+['end CirclePacking21.Generated\n']
        (a.out/(name+'.lean')).write_text(''.join(lines))
    # Each chunk uses its own short lookup lists and imports the shared row proofs.
    (a.out/'TraceTarget.lean').write_text(pre+f'\ndef target : Box 7 := {box(*z["target"])}\nend CirclePacking21.Generated\n')
    # Use row proofs by direct name, not arithmetic again.
    chunkmods=[]
    for first in range(0,len(chunks),16):
        nm='TraceChunks'+str(first//16);chunkmods.append(nm)
        ids=set()
        for _,hs,ds in chunks[first:first+16]:
            ids.update(hi[x]//64 for x in hs)
            ids.update((len(hi)+di[x])//64 for x in ds)
        lines=['import TraceTarget\n']+['import '+tablemods[i]+'\n' for i in sorted(ids)]+[pre]
        for k in range(first,min(first+16,len(chunks))):
            n,h,d=chunks[k];name='c'+str(k)
            hlist='['+','.join(f'({x},{H[x]})' for x in h)+']';dlist='['+','.join(f'(({x},{y}),{D[x,y]})' for x,y in d)+']'
            lines += [f'\ndef {name}H : HTable := {hlist}\ndef {name}D : DTable := {dlist}\ndef {name}B : Box 7 := {box(n.lo,n.hi)}\ndef {name}T : Tree 7 7 := {tree(n)}\n']
            for suffix,entries,pred,idx in [('H',h,'wallOK',hi),('D',d,'pairOK',di)]:
                lines.append(f'theorem {name}{suffix}OK : ∀ e ∈ {name}{suffix}, {pred} e := by\n  intro e he\n')
                if not entries:lines.append(f'  simp [{name}{suffix}] at he\n')
                else:
                    lines.append(f'  simp only [{name}{suffix},List.mem_cons,List.not_mem_nil,or_false] at he\n')
                    lines.append('  rcases he with '+' | '.join(['rfl']*len(entries))+'\n')
                    lines.extend('  · exact '+suffix.lower()+str(idx[x])+'\n' for x in entries)
            lines.append(f'theorem {name}OK : verify (weights {name}H {name}D) target {name}T {name}B = true := by decide\n')
            lines.append(f'theorem {name} (P : (Fin 7 → ℝ) → Prop) (hp : Bridge P) : Covers P target {name}B := chunk_sound P hp target {name}B {name}H {name}D {name}T {name}HOK {name}DOK {name}OK\n')
        lines.append('end CirclePacking21.Generated\n');(a.out/(nm+'.lean')).write_text(''.join(lines))
    # A separate merge module contains proof composition, not computational replay.
    lines=['import TraceTarget\n','import CirclePacking21Polar\n']+['import '+n+'\n' for n in chunkmods]+[pre]
    for nm,n,l,r in merges:
        lines.append(f'\ntheorem {nm} (P : (Fin 7 → ℝ) → Prop) (hp : Bridge P) : Covers P target {box(n.lo,n.hi)} := by\n  apply merge P target _ {n.tag[1]} {n.tag[2]}\n  · rw [show leftBox ({box(n.lo,n.hi)} : Box 7) {n.tag[1]} {n.tag[2]} = {box(n.left.lo,n.left.hi)} by apply box_eq <;> intro i <;> fin_cases i <;> decide]\n    exact {l} P hp\n  · rw [show rightBox ({box(n.lo,n.hi)} : Box 7) {n.tag[1]} {n.tag[2]} = {box(n.right.lo,n.right.hi)} by apply box_eq <;> intro i <;> fin_cases i <;> decide]\n    exact {r} P hp\n')
    for i,nm in names.items():lines.append(f'theorem root{i} (P : (Fin 7 → ℝ) → Prop) (hp : Bridge P) : Covers P target {box(roots[i].lo,roots[i].hi)} := {nm} P hp\n')
    # Assemble an explicit finite union of the chosen root boxes.
    lines.append('def rootBoxes : List (Box 7) := ['+','.join(box(roots[i].lo,roots[i].hi) for i in selected)+']\n')
    lines.append('theorem selected_checked (P : (Fin 7 → ℝ) → Prop) (hp : Bridge P) : ∀ b ∈ rootBoxes, Covers P target b := by\n  intro b hb\n  simp only [rootBoxes,List.mem_cons,List.not_mem_nil,or_false] at hb\n  rcases hb with '+' | '.join(['rfl']*len(selected))+'\n')
    lines.extend(f'  · exact root{i} P hp\n' for i in selected)
    lines.append('theorem alpha_cert : validAngle B B (angle alpha) := by\n  norm_num [validAngle,B,angle,alpha,S,CirclePacking21.Cosine.poly38]\n')
    lines.append('theorem selected_localization (x : Fin 7 → ℝ) (hx : CirclePacking21.Polar.Feasible x) (hc : ∃ b ∈ rootBoxes, InBox b x) : InBox target x :=\n  all_roots _ target rootBoxes (selected_checked _ (CirclePacking21.Polar.bridge alpha_cert)) x hx hc\n')
    lines.append('#print axioms selected_localization\n')
    lines.append('end CirclePacking21.Generated\n');(a.out/'TraceMerge.lean').write_text(''.join(lines))
    if frontier_original is not None:
        # This proof does not use the verifier's counters. Lean checks every
        # split equality, and composition proves that the frontier covers the
        # entire original box under any predicate P.
        lines=[pre]
        nfront=len(roots)
        lines.append(f'def frontierBox : Fin {nfront} → Box 7 := !['+
                     ','.join(box(n.lo,n.hi) for n in roots)+']\n')
        params=f'(P : (Fin 7 → ℝ) → Prop) (t : Box 7) (h : ∀ i : Fin {nfront}, Covers P t (frontierBox i))'
        def expr(link):
            tag,k=link
            return f'h {k}' if tag=='leaf' else f'frontierMerge{k} P t h'
        for k,(n,l,r) in enumerate(frontier_merges):
            lines.append(f'theorem frontierMerge{k} {params} : Covers P t {box(n.lo,n.hi)} := by\n'
                         f'  apply merge P t _ {n.tag[1]} {n.tag[2]}\n'
                         f'  · rw [show leftBox ({box(n.lo,n.hi)} : Box 7) {n.tag[1]} {n.tag[2]} = {box(n.left.lo,n.left.hi)} by apply box_eq <;> intro i <;> fin_cases i <;> decide]\n'
                         f'    exact {expr(l)}\n'
                         f'  · rw [show rightBox ({box(n.lo,n.hi)} : Box 7) {n.tag[1]} {n.tag[2]} = {box(n.right.lo,n.right.hi)} by apply box_eq <;> intro i <;> fin_cases i <;> decide]\n'
                         f'    exact {expr(r)}\n')
        lines.append(f'theorem frontier_cover {params} : Covers P t {box(frontier_original.lo,frontier_original.hi)} := {expr(frontier_top)}\n')
        lines.append('#print axioms frontier_cover\nend CirclePacking21.Generated\n')
        (a.out/'TraceFrontier.lean').write_text(''.join(lines))
        # Record exact frontier index and size for later parallel jobs.
        (a.out/'frontier_manifest.json').write_text(json.dumps(
            [{'index':i,'nodes':n.size,'lo':n.lo,'hi':n.hi} for i,n in enumerate(roots)]))
    if a.prefix:
        assert re.fullmatch(r'[A-Za-z][A-Za-z0-9]*',a.prefix)
        for f in list(a.out.glob('Trace*.lean')):
            contents=f.read_text().replace('CirclePacking21.Generated','CirclePacking21.Generated'+a.prefix)
            contents=re.sub(r'(?m)^import (Trace\w+)',lambda m:'import '+a.prefix+m[1],contents)
            (a.out/(a.prefix+f.name)).write_text(contents)
            f.unlink()
        if frontier_original is not None:
            (a.out/'frontier_manifest.json').rename(a.out/(a.prefix+'Manifest.json'))
        (a.out/(a.prefix+'Selection.json')).write_text(json.dumps({
            'prefix':a.prefix,'selected':selected,'root_count':len(roots),
            'original':None if frontier_original is None else [frontier_original.lo,frontier_original.hi]}))
    print('roots',len(selected),'nodes',sum(roots[i].size for i in selected),'chunks',len(chunks),'merges',len(merges),'rows',len(rows))
if __name__=='__main__':main()
