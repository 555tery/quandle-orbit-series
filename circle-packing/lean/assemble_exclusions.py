#!/usr/bin/env python3
"""Join completed exclusion proofs with the certified prefix bounds.

This is a partial proof, not a global cover. The original enumeration and
search are untouched. The manifest contains only imported proved words.
"""
import argparse
import json
import shutil
from pathlib import Path

# Only jobs whose individual conclusion is success are listed.
PLAN = [(8,0,4,'first'), (8,4,8,'next')] + [
    (m,0,16,'second') for m in range(9,14)] + [
    (9,16,16,'next'), (9,32,16,'next'),
    (10,16,16,'next'), (10,32,16,'next'), (11,16,16,'next'),
    (11,32,16,'next'), (12,16,16,'next'), (12,32,16,'next'),
    (13,16,16,'next'), (13,32,16,'next'),
    (9,48,16,'more'), (9,64,16,'more'),
    (9,80,16,'extra'), (10,48,16,'extra'), (11,48,16,'extra')]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('artifacts',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--check-shards',action='store_true')
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    def copy_module(d,name):
        for ext in ('.lean','.olean'):
            src=d/(name+ext)
            dst=a.out/src.name
            assert src.is_file(),src
            if dst.exists():
                assert dst.read_bytes()==src.read_bytes(),dst
            else:
                shutil.copy2(src,dst)
    prefix=a.artifacts/'prefix'
    v=json.loads((prefix/'verification.json').read_text())
    assert {r['module'] for r in v['modules']}=={'PrefixAllComplete'}
    for f in prefix.glob('*.lean'):
        copy_module(prefix,f.stem)
    assert (a.out/'PrefixAllComplete.olean').is_file()
    groups={m:[] for m in range(8,14)}
    imports=['import PrefixAllComplete']
    adapters=[]
    manifests={m:set() for m in range(8,14)}
    for m,start,limit,run in PLAN:
        d=a.artifacts/run/f'exclusion-m{m}-i{start}'
        s=json.loads((d/'summary.json').read_text())
        v=json.loads((d/'verification.json').read_text())
        order=(d/'build-order.txt').read_text().splitlines()
        assert len(order)==len(set(order))
        assert set(order)=={r['module'] for r in v['modules']}
        assert (s['walls'],s['start'],s['selected'])==(m,start,limit)
        assert not s['failures'] and len(s['certificates'])==limit
        assert [r['index'] for r in s['certificates']]==list(range(start,start+limit))
        for row in s['certificates']:
            word=tuple(row['word'])
            assert word not in manifests[m],word
            manifests[m].add(word)
        top=f'ExclusionBatchM{m}I{start:05d}'
        assert top in order
        for name in order:
            copy_module(d,name)
        imports.append('import '+top)
        # The earliest batch predates the expected/complete API. Adapt
        # its already checked individual theorems; no solver rerun.
        if 'theorem complete ' not in (d/(top+'.lean')).read_text():
            old=top
            top='Legacy'+old
            n=21-m
            words=['['+','.join(map(str,row['word']))+']' for row in s['certificates']]
            adapters += [f'namespace {top}',
                f'def expected : List (List ℕ) := ['+','.join(words)+']',
                f'def proofs : List {{w // PhysicalExclusion {n} w}} := [']
            for row in s['certificates']:
                ns=f"CirclePacking21.ExcludeM{m}I{row['index']:05d}"
                adapters.append(f'  ⟨{ns}.gapWord, by first | exact {ns}.physical_word_exclusion | exact {ns}.physical_word_exclusion PrefixAllComplete.large⟩'+(',' if row['index']!=start+limit-1 else ''))
            adapters += [']',
                f'theorem manifest : CirclePacking21.Composition.certifiedWords (PhysicalExclusion {n}) proofs = expected := by rfl',
                f'theorem complete (_h : CirclePacking21.PrefixBounds.LargePrefixBounds) (w : List ℕ) (hw : w ∈ expected) : PhysicalExclusion {n} w := by',
                '  rw [← manifest] at hw',
                '  exact CirclePacking21.Composition.certifiedWords_sound proofs hw',
                '#print axioms complete',f'end {top}']
        groups[m].append((top,limit))
    lines=imports+[
        'open CirclePacking21.NecessaryGeometry',
        'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
        *adapters,
        'namespace VerifiedExclusions',
        'theorem combine {P : List ℕ → Prop} (u v : List (List ℕ))',
        '    (hu : ∀ w ∈ u, P w) (hv : ∀ w ∈ v, P w) :',
        '    ∀ w ∈ u ++ v, P w := by',
        '  intro w hw',
        '  rcases List.mem_append.mp hw with h | h',
        '  · exact hu w h',
        '  · exact hv w h']
    for m,rows in groups.items():
        n=21-m
        total=sum(c for _,c in rows)
        names=[name for name,_ in rows]
        lines += [
            f'def words{m} : List (List ℕ) := '+' ++ '.join(x+'.expected' for x in names),
            f'theorem count{m} : words{m}.length = {total} ∧ words{m}.Nodup := by decide +kernel',
            f'theorem excluded{m} (w : List ℕ) (hw : w ∈ words{m}) : PhysicalExclusion {n} w := by']
        expr='('+names[-1]+'.complete PrefixAllComplete.large)'
        for name in reversed(names[:-1]):
            expr='(combine _ _ ('+name+'.complete PrefixAllComplete.large) '+expr+')'
        lines += ['  exact '+expr+' w hw',f'#print axioms excluded{m}',f'#print axioms count{m}']
    if a.check_shards:
        # The Python enumeration only suggests complete shards. The
        # emitted equality is independently reduced by Lean. Survivors
        # are allowed explicitly, not treated as geometric exclusions.
        from audit_cyclic_layouts import words,canonical
        SURVIVORS={(0,1,2,2,2,2,2,2),(0,2,1,2,2,2,2,2),(0,2,2,1,2,2,2,2),
            (0,2,2,2,1,2,2,2),(1,1,1,2,2,2,2,2),(1,1,2,1,2,2,2,2),(1,1,2,2,1,2,2,2)}
        for m in range(8,14):
            n=21-m
            available=manifests[m]
            candidates={}
            for w in words(n,m):
                if canonical(w):candidates.setdefault(w[:2],[]).append(w)
            completed=[]
            for (i,j),ws in sorted(candidates.items()):
                if not all(w in available or (m==13 and w in SURVIVORS) for w in ws):
                    continue
                tag=f'shard{m}_{i}_{j}'
                text='['+','.join('['+','.join(map(str,w))+']' for w in ws)+']'
                excluded=[w for w in ws if w in available]
                extext='['+','.join('['+','.join(map(str,w))+']' for w in excluded)+']'
                survivors=[w for w in ws if w not in available]
                survtext='['+','.join('['+','.join(map(str,w))+']' for w in survivors)+']'
                lines += [
                    f'def {tag} : List (List ℕ) := {text}',
                    f'def {tag}_exclusions : List (List ℕ) := {extext}',
                    f'def {tag}_survivors : List (List ℕ) := {survtext}',
                    f'theorem {tag}_manifest : CirclePacking21.Composition.manifestOK {n-2} {m} {i} {j} {tag} = true := by decide +kernel',
                    f'theorem {tag}_subset_check : {tag}_exclusions.all (fun w => decide (w ∈ words{m})) = true := by decide +kernel',
                    f'theorem {tag}_split_check : {tag}.all (fun w => decide (w ∈ {tag}_exclusions ∨ w ∈ {tag}_survivors)) = true := by decide +kernel',
                    f'theorem {tag}_complete (w : List ℕ) (hw : w ∈ CirclePacking21.Composition.canonicalShard {n-2} {m} {i} {j})',
                    f'    (hs : w ∉ {tag}_survivors) : PhysicalExclusion {n} w := by',
                    f'  have ha := CirclePacking21.Composition.manifest_complete _ {tag}_manifest hw',
                    f'  have hsplit : w ∈ {tag}_exclusions ∨ w ∈ {tag}_survivors := of_decide_eq_true (List.all_eq_true.mp {tag}_split_check w ha)',
                    '  rcases hsplit with he | hv',
                    f'  · exact excluded{m} w (of_decide_eq_true (List.all_eq_true.mp {tag}_subset_check w he))',
                    '  · exact False.elim (hs hv)',
                    f'#print axioms {tag}_complete']
                completed.append([i,j,len(ws)])
            print('profile',m,'checked candidates',len(available),'complete nonempty shards proposed',completed,flush=True)
    lines+=['end VerifiedExclusions']
    (a.out/'VerifiedExclusions.lean').write_text('\n'.join(lines)+'\n')
    (a.out/'build-order.txt').write_text('VerifiedExclusions\n')
    print('Joining',sum(c for _,_,c,_ in PLAN),'previously checked exclusions')

if __name__=='__main__':main()
