#!/usr/bin/env python3
"""Try a new geometric replay on the shared minimum count matrix.

No assertion about a Python search is trusted. The resulting module
proves physical_family_exclusion for all dominating words in Lean.
"""
import argparse,json,subprocess,sys
from itertools import accumulate
from pathlib import Path
from audit_cyclic_layouts import words,canonical
from generate_pruning_pilot import generate
from generate_exclusion_batch import SURVIVORS

def main():
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path)
    p.add_argument('seed',type=Path)
    p.add_argument('support',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--attempts',type=int,default=3)
    p.add_argument('--proposals',type=int,default=24,help='number of nearest distinct deficit patterns to score')
    p.add_argument('--budget',type=int,default=3000)
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=False)
    seed=json.loads(a.seed.read_text())
    support=json.loads(a.support.read_text())
    c=tuple(seed['c']);n=len(c);m=sum(c)
    assert c==tuple(support['word']) and not seed['cover']
    req=[tuple(x) for x in support['requirements']]
    assert req
    candidates=[]
    for w in words(n,m):
        if not canonical(w) or (m==13 and w in SURVIVORS):continue
        vs=list(dict.fromkeys(u[i:]+u[:i] for u in (w,w[::-1]) for i in range(n)))
        candidates.append((w,[(v,list(accumulate(v+v,initial=0))) for v in vs]))
    def find_matches(requirements):
        found={}
        for w,vs in candidates:
            for v,ps in vs:
                if all(ps[i+(j-i)%n]-ps[i]>=k for i,j,k in requirements):
                    found[w]=v;break
        return found
    base=find_matches(req)
    # A single-coordinate relaxation need not add a word: several arc
    # lower bounds can be redundant together. For each outside orbit,
    # use the closest orientation to construct its exact deficit vector.
    # This proposes a joint relaxation that includes both the seed
    # family and at least one previously unmatched canonical word.
    patterns=set()
    for w,vs in candidates:
        if w in base:continue
        deficits=[tuple(max(0,k-(ps[i+(j-i)%n]-ps[i])) for i,j,k in req)
                  for _,ps in vs]
        assert all(any(v) for v in deficits)
        best=min(deficits,key=lambda v:(sum(v),sum(x>0 for x in v),v))
        patterns.add(best)
    # Pareto pruning: a stronger pattern that already adds a word is
    # the better first attempt. Only the exact replay decides success.
    ordered=sorted(patterns,key=lambda v:(sum(v),sum(x>0 for x in v),v))
    frontier=[]
    for v in ordered:
        if any(all(x<=y for x,y in zip(u,v)) for u in frontier):continue
        frontier.append(v)
        if len(frontier)>=a.proposals:break
    proposals=[];seen=set()
    for deficit in frontier:
        modified=[(i,j,k-d) for (i,j,k),d in zip(req,deficit)]
        matched=find_matches(modified)
        assert set(base)<=set(matched) and len(matched)>len(base)
        variants=list(matched.values())+[c]
        prefixes=[list(accumulate(v+v,initial=0)) for v in variants]
        matrix=[[min(ps[u+(v-u)%n]-ps[u] for ps in prefixes)
                 for v in range(n)] for u in range(n)]
        key=tuple(tuple(row) for row in matrix)
        if key in seen:continue
        seen.add(key)
        proposals.append((len(matched),sum(deficit),deficit,matrix))
    # Prioritize the gain per unit of relaxation while keeping a bounded
    # number of searches. Each candidate family has a complete exact
    # count matrix and is independently checked by the Lean generator.
    proposals.sort(key=lambda t:(-(t[0]-len(base))/max(1,t[1]),-t[0],t[1],t[2]))
    print('seed family',len(base),'larger proposals',
          [(size,cost,sum(x>0 for x in d)) for size,cost,d,_ in proposals],flush=True)
    exporter=Path(__file__).with_name('export_pruning_pilot.py')
    for idx,(size,cost,deficit,matrix) in enumerate(proposals[:a.attempts]):
        name=f'ExcludeSyntheticM{m}Seed{seed["row"]}Try{idx}'
        matrix_path=a.out/(name+'.matrix.json')
        trace=a.out/(name+'.json')
        matrix_path.write_text(json.dumps(matrix))
        for mode in dict.fromkeys([seed['mode'],1,2,0]):
            trace.unlink(missing_ok=True)
            r=subprocess.run([sys.executable,str(exporter),str(a.root),str(trace),
                '--batch',seed['batch'],'--row',str(seed['row']),
                '--table',seed['table'],'--mode',str(mode),
                '--max-prefix',str(n),'--max-nodes',str(a.budget),
                '--count-matrix',str(matrix_path)])
            if r.returncode==0 and trace.is_file():break
        else:continue
        data=json.loads(trace.read_text())
        output=a.out/(name+'.lean')
        support_path=a.out/(name+'.support.json')
        generate(a.root.resolve(),trace,output,namespace=name,stream_nodes=64,
            allow_large_prefix=True,support_out=support_path,relax_counts=True,minimize_counts=True)
        actual=find_matches(json.loads(support_path.read_text())['requirements'])
        large='theorem physical_word_exclusion (hlarge' in output.read_text()
        assert c in actual
        print('synthetic family',len(base),'->',len(actual),'events',len(data['trace']),flush=True)
        (a.out/'summary.json').write_text(json.dumps({'walls':m,'start':0,'selected':1,
            'module':name,'certificates':[{'index':seed['row'],'name':name,'word':c,
            'events':len(data['trace']),'large':large}],'failures':[],
            'seed_family':len(base),'candidate_family_union':len(actual)},indent=2))
        (a.out/'build-order.txt').write_text(name+'\n')
        return
    raise SystemExit('No synthetic family certificate found within the search budget')

if __name__=='__main__':main()
