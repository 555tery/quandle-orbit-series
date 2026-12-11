#!/usr/bin/env python3
"""Join independently checked actual-radius shards.

Only their semantic theorems are composed. Adjacent checkpoint equality
is checked by Lean's elaborator, and complete coverage requires the
initial box and empty final stack, both explicitly kernel-checked.
"""
import argparse
import json
from pathlib import Path
import shutil

def main():
    p=argparse.ArgumentParser()
    p.add_argument('shards',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--full',action='store_true')
    p.add_argument('--start',type=int,default=0,help='first segment of this contiguous certified interval')
    p.add_argument('--word-tag',default='',help='unique namespace prefix for this surviving class')
    a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
    meta=[]
    for d in sorted(a.shards.iterdir()):
        if not d.is_dir():continue
        original=d/'original';actual=d/'actual'
        m=json.loads((original/'summary.json').read_text())
        report=json.loads((actual/'verification.json').read_text())
        order=(actual/'build-order.txt').read_text().splitlines()
        assert set(order)=={r['module'] for r in report['modules']}
        assert 'Actual'+m['top'] in order
        for src in (original,actual):
            for f in src.iterdir():
                if f.suffix not in ('.lean','.olean'):continue
                dest=a.out/f.name
                if dest.exists():
                    assert f.stem=='CoverRoots',f.name
                    if f.suffix=='.lean':assert dest.read_bytes()==f.read_bytes()
                else:shutil.copy2(f,dest)
        meta.append(m)
    assert meta
    meta.sort(key=lambda m:m['first_segment'])
    pos=a.start;total=meta[0]['segments_total']
    if a.word_tag:
        import re
        assert re.fullmatch(r'[A-Z][A-Za-z0-9_]*',a.word_tag)
        assert all(m.get('word_tag')==a.word_tag for m in meta)
        assert all(m.get('gap_word')==meta[0].get('gap_word') for m in meta)
    for m in meta:
        assert m['first_segment']==pos and m['segments_total']==total
        pos+=m['segments_generated']
    assert pos<=total
    if a.full:assert a.start==0 and pos==total
    namespace='CirclePacking21.'+a.word_tag+'JoinedActualCover'
    module=a.word_tag+'JoinActualCover'
    names=[m['top'] for m in meta]
    lines=['import Actual'+n for n in names]
    lines+=['open CirclePacking21.Global CirclePacking21.NecessaryGeometry',
            'open CirclePacking21.Integration.ActualReplay CirclePacking21.OriginalCoverRoots',
            'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
            'namespace '+namespace,
            'def gapWord := CirclePacking21.'+names[0]+'.gapWord',
            'def firstStack := CirclePacking21.'+names[0]+'.streamStack0',
            'def lastStack := CirclePacking21.'+names[-1]+'.streamStack1',
            'theorem rank_checked : wordRankOK gapWord := by decide +kernel',
            'def Pending (b : ℝ) (stack : List (Box 8)) : Prop :=',
            '  ∃ d ∈ stack, CirclePacking21.Replay.HasPoint',
            '    (Feasible 1024 gapWord b (wordEquiv gapWord rank_checked)) d',
            'def Localized (b : ℝ) : Prop := ∃ y : Fin 7 → ℝ,',
            '  FineWitness b y ∧ CirclePacking21.Polar.Feasible y ∧ ∃ q ∈ roots, InBox q y']
    # Each lemma composes one checked proof with the tail, not a new
    # arithmetic replay. Typechecking detects any checkpoint mismatch.
    for i in reversed(range(len(names))):
        n=names[i]
        lines += [f'theorem tail{i} (b : ℝ) (hb : 2 ≤ b)',
                  f'    (hp : Pending b CirclePacking21.{n}.streamStack0) :',
                  '    Pending b lastStack ∨ Localized b := by',
                  f'  rcases CirclePacking21.Actual{n}.checked_actual_fine_segment b hb hp with hn | hf']
        if i+1==len(names):lines+=['  · exact Or.inl hn']
        else:lines+=[f'  · exact tail{i+1} b hb hn']
        lines+=['  · exact Or.inr hf']
    lines += ['theorem prefix_coverage (b : ℝ) (hb : 2 ≤ b) (hp : Pending b firstStack) :',
              '    Pending b lastStack ∨ Localized b := tail0 b hb hp',
              '#print axioms prefix_coverage']
    if a.full:
        lines+=['theorem cover (hd : wordRankOK gapWord) (b : ℝ) (hb : 2 ≤ b)',
                '    (x : Fin 8 → ℝ) (hx : InBox (initialBox 8 1024) x)',
                '    (hp : Feasible 1024 gapWord b (wordEquiv gapWord hd) x) : Localized b := by',
                '  have hinit : firstStack = [initialBox 8 1024] := by decide +kernel',
                '  have hend : lastStack = [] := by decide +kernel',
                '  have h : Pending b firstStack := ⟨_,by rw [hinit]; simp,x,hx,hp⟩',
                '  rcases prefix_coverage b hb h with hn | hf',
                '  · obtain ⟨d,hd,_⟩ := hn',
                '    rw [hend] at hd',
                '    simp at hd',
                '  · exact hf',
                '#print axioms cover']
    lines+=['end '+namespace]
    (a.out/(module+'.lean')).write_text('\n'.join(lines)+'\n')
    (a.out/'build-order.txt').write_text(module+'\n')
    (a.out/'actual-assembly.json').write_text(json.dumps({'first_segment':a.start,'segments':pos-a.start,'end_segment':pos,'total':total,'full':a.full,'shards':len(meta),'namespace':namespace,'module':module,'gap_word':meta[0].get('gap_word')},indent=2))
    print('Actual-radius join:',a.start,'to',pos,'of',total,'segments; complete:',a.full)

if __name__=='__main__':main()
