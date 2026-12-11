#!/usr/bin/env python3
"""Replay a bounded, deterministic batch of archived excluded N21 words.

The archive counters are used for scheduling only. Every exported word
must close by explicit replay, and every Lean exclusion is a proof term.
Large prefix cuts depend on the independent LargePrefixBounds theorem.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import numpy as np
from audit_cyclic_layouts import words,canonical
from generate_pruning_pilot import generate,angle_source,load_table

SURVIVORS={
(0,1,2,2,2,2,2,2),(0,2,1,2,2,2,2,2),(0,2,2,1,2,2,2,2),
(0,2,2,2,1,2,2,2),(1,1,1,2,2,2,2,2),(1,1,2,1,2,2,2,2),(1,1,2,2,1,2,2,2)}

def main():
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--walls',type=int,required=True,choices=range(8,14))
    p.add_argument('--start',type=int,default=0);p.add_argument('--limit',type=int,default=8)
    p.add_argument('--budget',type=int,default=300000)
    p.add_argument('--chunk',type=int,default=64)
    p.add_argument('--group',type=int,default=8)
    p.add_argument('--group-events',type=int,default=4096)
    p.add_argument('--relax-counts',action='store_true')
    p.add_argument('--minimize-counts',action='store_true')
    p.add_argument('--witness-only',action='store_true',help='defer family membership checks to the global union; still check all universal witness theorems')
    p.add_argument('--family-budget',type=int,default=0,help='check only this many greedily selected witnesses after scanning the candidate batch')
    p.add_argument('--stride',type=int,default=1,help='sample a spread of canonical indices rather than nearby words')
    p.add_argument('--orbit-score',action='store_true',help='score witnesses over all orientations; final transport is checked in the family join')
    p.add_argument('--known',type=Path,help='optional previously covered words JSON, used only to score marginal gain')
    p.add_argument('--uncovered',action='store_true',help='choose a bounded scan from the complement of known coverage')
    a=p.parse_args();m=a.walls;n=21-m;root=a.root.resolve();out=a.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    expected=[w for w in words(n,m) if canonical(w) and not (m==13 and w in SURVIVORS)]
    assert a.stride>0 and (not a.orbit_score or a.family_budget)
    assert not a.witness_only or a.relax_counts
    known={tuple(w) for w in json.loads(a.known.read_text())} if a.known else set()
    assert known<=set(expected), 'known list contains a different profile or survivor'
    if a.uncovered:
        assert a.known and a.family_budget and a.orbit_score
        pool=[i for i,w in enumerate(expected) if w not in known]
        indices=pool[a.start:a.start+a.limit*a.stride:a.stride]
    else:
        indices=list(range(a.start,min(len(expected),a.start+a.limit*a.stride),a.stride))
    selected=[expected[i] for i in indices];assert selected
    print('known coverage',len(known),'of',len(expected),'scanned',len(selected),flush=True)
    rows={w:[] for w in selected}
    for f in sorted(root.glob('*.npz')):
        with np.load(f,allow_pickle=False) as z:
            if not {'compositions','results'}.issubset(z.files):continue
            for j,row in enumerate(z['compositions']):
                w=tuple(map(int,row))
                if w in rows:rows[w].append((f.name,j,list(map(int,z['results'][j]))))
    exporter=Path(__file__).with_name('export_pruning_pilot.py')
    names=[];stats=[];failures=[];rowsets={};tables={};family_union=set();family_matches={}
    # Prefix sums give each directed cyclic wall count in O(1).
    # This is an audit of potential reuse, not a proof of exclusion.
    from itertools import accumulate
    candidates_prefix=[(w,list(accumulate(w+w,initial=0))) for w in expected]
    scored={}
    if a.orbit_score:
        oriented=[(w,[list(accumulate(v+v,initial=0)) for v in dict.fromkeys(u[i:]+u[:i] for u in (w,w[::-1]) for i in range(n))]) for w in expected if w not in known]
    assert a.group>0 and a.group_events>0
    for i,w in zip(indices,selected):
        name=(f'ExcludeResidualM{m}B{a.start:05d}I{i:05d}' if a.uncovered else f'ExcludeM{m}I{i:05d}')
        trace=out/(name+'.json')
        candidates=sorted(rows[w],key=lambda x:(x[2][2]!=0 or x[2][3]!=0,x[2][0],x[0]))
        ok=False
        for batch,row,result in candidates[:2]:
            preferred=0 if batch.startswith(('search_','v3_')) else 1
            parts=batch.removesuffix('.npz').split('_')
            if batch.startswith('prop_') and len(parts)>4 and parts[4] in ('0','1','2'):preferred=int(parts[4])
            for mode in dict.fromkeys([preferred,0,1,2]):
                trace.unlink(missing_ok=True)
                run=subprocess.run([sys.executable,str(exporter),str(root),str(trace),
                    '--batch',batch,'--row',str(row),'--mode',str(mode),
                    '--max-nodes',str(a.budget),'--max-prefix',str(n)])
                if run.returncode==0 and trace.is_file():
                    ok=True;break
            if ok:break
        if not ok:
            failures.append({'index':i,'word':w,'archive_candidates':len(candidates)})
            continue
        d=json.loads(trace.read_text())
        assert tuple(d['c'])==w and d['grid']==256 and not d.get('cover',False)
        support=out/(name+'.support.json')
        rowsets[name]=generate(root,trace,out/(name+'.lean'),namespace=name,stream_nodes=a.chunk,allow_large_prefix=True,support_out=support,relax_counts=a.relax_counts,minimize_counts=a.minimize_counts)
        req=json.loads(support.read_text())['requirements']
        matched={v for v,ps in candidates_prefix if all(ps[i+(j-i)%n]-ps[i]>=k for i,j,k in req)}
        assert w in matched
        family_union.update(matched)
        family_matches[name]=matched
        if a.orbit_score:
            scored[name]={v for v,pss in oriented if any(all(ps[i+(j-i)%n]-ps[i]>=k for i,j,k in req) for ps in pss)}
            print('orbit score',name,len(scored[name]),flush=True)
        else:scored[name]=matched-known
        print('count support',name,len(req),'candidate classes',len(matched),flush=True)
        tables[name]=(root/d.get('table','bounds.npz')).resolve()
        src=(out/(name+'.lean')).read_text()
        assert 'theorem physical_word_exclusion' in src
        needs_large='theorem physical_word_exclusion (hlarge' in src
        names.append((name,needs_large));stats.append({'index':i,'name':name,'word':w,'events':len(d['trace']),'large':needs_large,
            'count_support':len(req),'candidate_family_size':len(matched)})
    scanned=len(selected)
    if a.family_budget:
        assert a.relax_counts and a.family_budget>0
        # The candidate pool is an untrusted search heuristic. Maximize
        # marginal coverage per replay event; the final list is verified
        # against the relaxed matrices by Lean. No scanned word is
        # counted as proved merely because it was scanned.
        pool={name:(large,row) for (name,large),row in zip(names,stats)}
        covered=set()
        chosen=[]
        while pool and len(chosen)<a.family_budget:
            name=max(sorted(pool),key=lambda name:
                (len(scored[name]-covered)/max(1,pool[name][1]['events']),
                 len(scored[name]-covered)))
            gain=scored[name]-covered
            if not gain:break
            chosen.append(name)
            covered.update(gain)
            del pool[name]
        assert chosen
        keep=set(chosen)
        for name,_ in names:
            if name not in keep:
                for suffix in ('.lean','.json','.support.json'):
                    (out/(name+suffix)).unlink(missing_ok=True)
        stats=[row for row,(name,_) in zip(stats,names) if name in keep]
        names=[row for row in names if row[0] in keep]
        selected=[row['word'] for row in stats]
        family_union=set().union(*(family_matches[name] for name,_ in names))
        print('greedy selection',scanned,'scanned',len(names),'witnesses',
              len(family_union),'direct candidate words;',len(covered),'marginal scored words',flush=True)
    scan_failures=failures if a.family_budget else []
    if a.family_budget:failures=[] # abandoned scan candidates were not selected for proof
    # Group small classes, sharing exactly the union of their used
    # angle rows. Heavy classes retain their own standalone module.
    # The generated geometry/theorem namespaces do not change.
    groups=[];pending=[];cost=0
    for row,(name,large) in zip(stats,names):
        if pending and (len(pending)>=a.group or cost+row['events']>a.group_events or tables[name]!=tables[pending[0]]):
            groups.append(pending);pending=[];cost=0
        pending.append(name);cost+=row['events']
    if pending:groups.append(pending)
    # Reuse an identical sparse angle certificate across groups. Do not
    # enlarge the tree: the event checker then sees precisely the same
    # rows and lookup costs as before. Each group is still checked.
    from collections import Counter
    signatures=[]
    for group in groups:
        hu=frozenset().union(*(rowsets[x][0] for x in group))
        du=frozenset().union(*(rowsets[x][1] for x in group))
        signatures.append((tables[group[0]],hu,du))
    frequencies=Counter(signatures)
    imports=[];row_before=0;row_after=0;common={}
    for j,(group,sig) in enumerate(zip(groups,signatures)):
        row_before+=sum(len(rowsets[x][0])+len(rowsets[x][1]) for x in group)
        table,hu,du=sig
        if len(group)==1 and frequencies[sig]==1:
            imports+=group
            row_after+=len(hu)+len(du)
            continue
        tag=f'ExcludeGroup{"Residual" if a.uncovered else ""}M{m}I{a.start:05d}G{j:03d}'
        headers=set()
        bodies=[]
        if frequencies[sig]>1:
            if sig not in common:
                module=f'ExcludeAngles{"Residual" if a.uncovered else ""}M{m}I{a.start:05d}G{j:03d}'
                ns='CirclePacking21.'+module
                tab=load_table(table)
                shared=angle_source(256,tab['H'],tab['D'],hu,du)
                (out/(module+'.lean')).write_text(
                    'import CirclePacking21CoarseTable\n'
                    'set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace '+ns+'\n'+shared+
                    '\n#print axioms hsTree_valid\n#print axioms dsTree_valid\nend '+ns+'\n')
                common[sig]=(module,ns)
                imports.append(module)
                row_after+=len(hu)+len(du)
            module,ns=common[sig]
            headers.add('import '+module)
        else:
            row_after+=len(hu)+len(du)
            ns='CirclePacking21.'+tag+'Angles'
            tab=load_table(table)
            shared=angle_source(256,tab['H'],tab['D'],hu,du)
            bodies.append('set_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace '+ns+'\n'+shared+
                          '\n#print axioms hsTree_valid\n#print axioms dsTree_valid\nend '+ns)
        for name in group:
            f=out/(name+'.lean');src=f.read_text()
            marker='namespace CirclePacking21.'+name+'\n'
            begin=src.index(marker)+len(marker)
            end=src.index('def counts :',begin)
            src=src[:begin]+'open '+ns+'\n'+src[end:]
            headers.update(x for x in src.splitlines() if x.startswith('import '))
            bodies.append('\n'.join(x for x in src.splitlines() if not x.startswith('import ')))
            f.unlink()
        (out/(tag+'.lean')).write_text('\n'.join(sorted(headers))+'\n\n'+'\n\n'.join(bodies)+'\n')
        imports.append(tag)
    print('angle row checks',row_before,'->',row_after,'modules',len(imports),
          'shared certificates',len(common),flush=True)
    batch=f'ExclusionBatch{"Residual" if a.uncovered else ""}M{m}I{a.start:05d}'
    (out/'summary.json').write_text(json.dumps({'walls':m,'start':a.start,'total':len(expected),
        'selected':len(selected),'scanned':scanned,'family_budget':a.family_budget,'certificates':stats,'failures':failures,
        'scan_failures':scan_failures,'stride':a.stride,'orbit_score':a.orbit_score,'module':batch,'known_count':len(known),'witness_only':a.witness_only,
        'candidate_family_union':len(family_union),'row_checks_before':row_before,'row_checks_after':row_after,'arithmetic_modules':len(imports)},indent=2))
    lines=['import CirclePacking21PrefixBridge']+['import '+name for name in imports]
    lines+=['open CirclePacking21.Composition CirclePacking21.NecessaryGeometry CirclePacking21.PrefixBounds',
        'set_option maxHeartbeats 0','set_option maxRecDepth 100000',f'namespace {batch}',
        f'def cases (h : LargePrefixBounds) : List {{w // PhysicalExclusion {n} w}} := [']
    lines += ['  ⟨CirclePacking21.'+name+'.gapWord, CirclePacking21.'+name+'.physical_word_exclusion'+(' h' if large else '')+'⟩'+(',' if j+1<len(names) else '') for j,(name,large) in enumerate(names)]
    lines+= [']',f'theorem excluded (h : LargePrefixBounds) (w : List ℕ) (hw : w ∈ certifiedWords (PhysicalExclusion {n}) (cases h)) : PhysicalExclusion {n} w :=',
             '  certifiedWords_sound (cases h) hw','#print axioms excluded',f'end {batch}']
    if not failures:
        lines.pop() # namespace end
        lines += ['def expected : List (List ℕ) := ['+','.join('['+','.join(map(str,w))+']' for w in selected)+']',
                  f'theorem manifest (h : LargePrefixBounds) : certifiedWords (PhysicalExclusion {n}) (cases h) = expected := by rfl',
                  f'theorem complete (h : LargePrefixBounds) (w : List ℕ) (hw : w ∈ expected) : PhysicalExclusion {n} w := by',
                  '  rw [← manifest h] at hw','  exact excluded h w hw','#print axioms complete',f'end {batch}']
    if a.relax_counts and not a.witness_only:
        # Assign each candidate to only one witness. Python proposes
        # the assignment, but every membership test is independently
        # recomputed by Lean against the actual relaxed parameters.
        remaining=set(family_union)
        assignments=[]
        for name,large in sorted(names,key=lambda row:(-len(family_matches[row[0]]),row[0])):
            matched=sorted(remaining & family_matches[name])
            remaining.difference_update(matched)
            if matched:assignments.append((name,large,matched))
        assert not remaining
        lines += ['namespace '+batch+'.Family',
            'open CirclePacking21.ReplayRules',
            'theorem combine (u v : List (List ℕ))',
            f'    (hu : ∀ w ∈ u, PhysicalExclusion {n} w)',
            f'    (hv : ∀ w ∈ v, PhysicalExclusion {n} w) :',
            f'    ∀ w ∈ u ++ v, PhysicalExclusion {n} w := by',
            '  intro w hw',
            '  rcases List.mem_append.mp hw with hh | hh',
            '  · exact hu w hh','  · exact hv w hh']
        blocks=[]
        for j,(name,large,matched) in enumerate(assignments):
            ns='CirclePacking21.'+name
            predicate=f'(fun w : List ℕ => decide ({ns}.params.m = w.sum ∧ ∀ i j : Fin {n}, {ns}.params.C i j ≤ cyclicCount w i.val j.val))'
            lines += [f'def accepts{j} : List ℕ → Bool := {predicate}',
                f'theorem accepts{j}_sound (h : LargePrefixBounds) (w : List ℕ) (hw : accepts{j} w = true) : PhysicalExclusion {n} w := by',
                f'  have hh : {ns}.params.m = w.sum ∧ ∀ i j : Fin {n}, {ns}.params.C i j ≤ cyclicCount w i.val j.val := of_decide_eq_true hw',
                f'  exact {ns}.physical_family_exclusion'+(' h' if large else '')+' w hh.1 hh.2']
            for start in range(0,len(matched),32):
                tag=f'block{j}_{start//32}'
                words_text='['+','.join('['+','.join(map(str,w))+']' for w in matched[start:start+32])+']'
                lines += [f'def {tag} : List (List ℕ) := {words_text}',
                    f'theorem {tag}_checked : {tag}.all accepts{j} = true := by decide +kernel',
                    f'theorem {tag}_sound (h : LargePrefixBounds) : ∀ w ∈ {tag}, PhysicalExclusion {n} w := by',
                    f'  intro w hw; exact accepts{j}_sound h w (List.all_eq_true.mp {tag}_checked w hw)']
                blocks.append(tag)
        assert blocks
        # A balanced tree keeps proof size and elaboration depth small.
        level=0
        while len(blocks)>1:
            next_blocks=[]
            for j in range(0,len(blocks),2):
                if j+1==len(blocks):
                    next_blocks.append(blocks[j]);continue
                u,v=blocks[j:j+2]
                tag=f'merge{level}_{j//2}'
                lines += [f'def {tag} := {u} ++ {v}',
                    f'theorem {tag}_sound (h : LargePrefixBounds) : ∀ w ∈ {tag}, PhysicalExclusion {n} w :=',
                    f'  combine {u} {v} ({u}_sound h) ({v}_sound h)']
                next_blocks.append(tag)
            blocks=next_blocks;level+=1
        lines += [f'def words := {blocks[0]}',
            f'theorem covered (h : LargePrefixBounds) : ∀ w ∈ words, PhysicalExclusion {n} w := {blocks[0]}_sound h',
            f'theorem count : words.length = {len(family_union)} ∧ words.Nodup := by decide +kernel',
            '#print axioms covered','#print axioms count',
            'end '+batch+'.Family']
        (out/'family-words.json').write_text(json.dumps(sorted(family_union)))
    (out/(batch+'.lean')).write_text('\n'.join(lines)+'\n')
    (out/'build-order.txt').write_text('\n'.join(imports+[batch])+'\n')
    print('selected',len(selected),'certificates',len(names),'failures',len(failures),'events',sum(x['events'] for x in stats),flush=True)
    # Preserve partial evidence, but never label an incomplete batch complete.
    if failures:raise SystemExit(2)
if __name__=='__main__':main()
