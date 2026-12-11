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
    proposals=[]
    # Relax a single support coordinate and maximize coverage. The
    # common matrix uses all directed arc constraints, not only the
    # originally recorded path support.
    for i,j,k in req:
        modified=[(u,v,(k-1 if (u,v)==(i,j) else h)) for u,v,h in req]
        matched=find_matches(modified)
        if len(matched)<=len(base):continue
        variants=list(matched.values())+[c]
        prefixes=[list(accumulate(v+v,initial=0)) for v in variants]
        matrix=[[min(ps[u+(v-u)%n]-ps[u] for ps in prefixes)
                 for v in range(n)] for u in range(n)]
        proposals.append((len(matched),i,j,matrix))
    proposals.sort(key=lambda t:(-t[0],t[1],t[2]))
    print('seed family',len(base),'larger proposals',[(z,i,j) for z,i,j,_ in proposals],flush=True)
    exporter=Path(__file__).with_name('export_pruning_pilot.py')
    for idx,(size,i,j,matrix) in enumerate(proposals[:a.attempts]):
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
