#!/usr/bin/env python3
"""Attach actual-radius semantic proofs to existing checked cover modules.

No numerical replay is regenerated. The wrapper consumes checked_segment
from the original modules and proves only the new geometric implication.
"""
import argparse
from pathlib import Path
import re

LEAF=r'theorem checked_segment\s'
MERGE=r'def streamStack0 := CirclePacking21\.(\w+)\.streamStack0'
END=r'def streamStack1 := CirclePacking21\.(\w+)\.streamStack1'
NS=r'namespace CirclePacking21\.(\w+)\n([\s\S]*?)\nend CirclePacking21\.\1\b'

def statement(ns):
    return f"""namespace CirclePacking21.Actual{ns}
open CirclePacking21.{ns}
open CirclePacking21.Global
open CirclePacking21.Integration.ActualReplay
theorem checked_actual_segment (b : ℝ) (hb : 2 ≤ b)
    (e : (Fin 8 ⊕ Fin 13) ≃ Fin (8+13))
    (hp : ∃ d ∈ streamStack0, CirclePacking21.Replay.HasPoint
      (Feasible 1024 gapWord b e) d) :
    (∃ d ∈ streamStack1, CirclePacking21.Replay.HasPoint
      (Feasible 1024 gapWord b e) d) ∨
    (∃ d ∈ streamTerminals0, ∃ x, InBox d x ∧ Feasible 1024 gapWord b e x ∧
      (∃ i : Fin 8, x i = 0)) := by
"""

def body(ns,src):
    h=statement(ns)
    if re.search(LEAF,src):
        assert 'theorem necessary_geometry' in src
        h+='''  apply checked_segment _ _ hp
  apply CirclePacking21.Integration.ActualReplay.necessary gapWord params b e
    (CirclePacking21.NecessaryGeometry.word_necessary 1024 gapWord params
      profile_checked necessary_geometry) hb (by decide)
  norm_num [params,CirclePacking21.Table.q]
'''
        children=[]
    else:
        a=re.search(MERGE,src);z=re.search(END,src)
        assert a and z,ns
        a,z=a.group(1),z.group(1)
        children=[a,z]
        h+=f"""  rcases CirclePacking21.Actual{a}.checked_actual_segment b hb e hp with hn | ht
  · rcases CirclePacking21.Actual{z}.checked_actual_segment b hb e hn with hn' | ht'
    · exact Or.inl hn'
    · obtain ⟨d,hd,x,hx,hp',hz⟩ := ht'
      exact Or.inr ⟨d,List.mem_append_right _ hd,x,hx,hp',hz⟩
  · obtain ⟨d,hd,x,hx,hp',hz⟩ := ht
    exact Or.inr ⟨d,List.mem_append_left _ hd,x,hx,hp',hz⟩
"""
    h+='#print axioms checked_actual_segment\n'
    h+='''open CirclePacking21.OriginalCoverRoots
theorem word_rank_checked : wordRankOK gapWord := by decide +kernel
theorem checked_actual_fine_segment (b : ℝ) (hb : 2 ≤ b)
    (hp : ∃ d ∈ streamStack0, CirclePacking21.Replay.HasPoint
      (Feasible 1024 gapWord b (wordEquiv gapWord word_rank_checked)) d) :
    (∃ d ∈ streamStack1, CirclePacking21.Replay.HasPoint
      (Feasible 1024 gapWord b (wordEquiv gapWord word_rank_checked)) d) ∨
    (∃ y : Fin 7 → ℝ, FineWitness b y ∧ CirclePacking21.Polar.Feasible y ∧
      ∃ d ∈ roots, InBox d y) := by
'''
    if not children:
        h+='''  rcases checked_actual_segment b hb _ hp with hn | ht
  · exact Or.inl hn
  · obtain ⟨d,hd,x,hx,hp',_⟩ := ht
    exact Or.inr (word_terminal_coverage gapWord word_rank_checked params roots
      streamTerminals0 radialLinks radialLinks_checked (by decide +kernel)
      d hd x hx b hp' profile_checked)
'''
    else:
        a,z=children
        h+=f"""  rcases CirclePacking21.Actual{a}.checked_actual_fine_segment b hb hp with hn | hf
  · exact CirclePacking21.Actual{z}.checked_actual_fine_segment b hb hn
  · exact Or.inr hf
"""
    return h+'#print axioms checked_actual_fine_segment\nend CirclePacking21.Actual'+ns+'\n',children

def main():
    p=argparse.ArgumentParser()
    p.add_argument('original',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--complete-top',help='namespace of the completely checked original replay')
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    files=sorted(a.original.glob('*.lean'))
    owners={};blocks={}
    for file in files:
        items=[]
        for ns,src in re.findall(NS,file.read_text()):
            if 'theorem checked_word_segment' not in src:continue
            assert ns not in owners
            owners[ns]=file.stem
            items.append((ns,src))
        if items:blocks[file.stem]=items
    order=[]
    # Dependencies may come from a separate previously certified shard.
    for module,items in blocks.items():
        imports={module,'CirclePacking21Integration','CoverRoots'}
        pieces=[]
        for ns,src in items:
            proof,children=body(ns,src)
            for child in children:
                owner=owners[child]
                if owner!=module:imports.add('Actual'+owner)
            pieces.append(proof)
        name='Actual'+module
        (a.out/(name+'.lean')).write_text(
            '\n'.join('import '+x for x in sorted(imports))+
            '\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+
            '\n'.join(pieces))
        order.append(name)
    if a.complete_top:
        top=a.complete_top
        owner=owners[top]
        name='CompleteActualCover'
        src=f"""import Actual{owner}
open CirclePacking21.Global CirclePacking21.NecessaryGeometry
open CirclePacking21.Integration.ActualReplay
open CirclePacking21.OriginalCoverRoots
namespace CirclePacking21.CompleteActualCover
open CirclePacking21.{top}
theorem cover (hd : wordRankOK gapWord) (b : ℝ) (hb : 2 ≤ b)
    (x : Fin 8 → ℝ) (hx : InBox (initialBox 8 1024) x)
    (hp : Feasible 1024 gapWord b (wordEquiv gapWord hd) x) :
    ∃ y : Fin 7 → ℝ, FineWitness b y ∧ CirclePacking21.Polar.Feasible y ∧
      ∃ q ∈ roots, InBox q y := by
  have hinit : streamStack0 = [initialBox 8 1024] := by decide +kernel
  have hfinal : streamStack1 = [] := by decide +kernel
  have h : ∃ d ∈ streamStack0, CirclePacking21.Replay.HasPoint
      (Feasible 1024 gapWord b (wordEquiv gapWord hd)) d :=
    ⟨initialBox 8 1024,by rw [hinit];simp,x,hx,hp⟩
  rcases CirclePacking21.Actual{top}.checked_actual_fine_segment b hb h with hn | hf
  · rw [hfinal] at hn
    simp at hn
  · exact hf
#print axioms cover
end CirclePacking21.CompleteActualCover
"""
        (a.out/(name+'.lean')).write_text(src)
        order.append(name)
    assert order
    (a.out/'build-order.txt').write_text('\n'.join(order)+'\n')
    print('Generated semantic wrappers:',len(order),'for',len(owners),'proof namespaces')

if __name__=='__main__':main()
