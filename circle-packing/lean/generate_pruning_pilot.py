#!/usr/bin/env python3
"""Convert exact original pruning events to a Lean tree with path witnesses.
This checks arithmetic only; Necessary p P is a separate geometric obligation."""
import json,sys
from pathlib import Path
from collections import Counter
from functools import lru_cache
import numpy as np

@lru_cache(maxsize=2)
def load_table(path):
    # Read the pinned compressed table once for all certificate modules.
    # Keep NumPy storage; convert only queried entries to Python integers
    # before arithmetic (no machine-integer overflow in path witnesses).
    with np.load(path,allow_pickle=False) as z:
        return {key:z[key] for key in ('H','D','alpha','pair_min')}

def angle_source(N,H,D,usedH,usedD):
    def checked_rows(name,typ,predicate,checker,sound,rows):
        # Small independent kernel reductions; combine them by a balanced
        # append proof rather than a massive tactic-generated disjunction.
        lines=[]; size=32; names=[]
        for i in range(0,len(rows),size):
            tag=f'{name}Block{i//size}'
            lines.append(f'def {tag} : {typ} := ['+','.join(rows[i:i+size])+']')
            lines.append(f'theorem {tag}_valid : ∀ e ∈ {tag}, CirclePacking21.CoarseTable.{predicate} {N} e :=\n'
                         f'  CirclePacking21.CoarseTable.{sound} {N} {tag} (by decide +kernel)')
            names.append(tag)
        if not names:
            lines.append(f'def {name} : {typ} := []')
            lines.append(f'theorem {name}_valid : ∀ e ∈ {name}, CirclePacking21.CoarseTable.{predicate} {N} e := by simp [{name}]')
            return '\n'.join(lines)
        level=0
        while len(names)>1:
            nxt=[]
            for i in range(0,len(names),2):
                if i+1==len(names):nxt.append(names[i]);continue
                a,b=names[i:i+2];tag=f'{name}Merge{level}_{i//2}'
                lines.append(f'def {tag} : {typ} := {a} ++ {b}')
                lines.append(f'theorem {tag}_valid : ∀ e ∈ {tag}, CirclePacking21.CoarseTable.{predicate} {N} e :=\n'
                             f'  CirclePacking21.CoarseTable.rows_append _ {a} {b} {a}_valid {b}_valid')
                nxt.append(tag)
            names=nxt;level+=1
        lines.append(f'def {name} : {typ} := {names[0]}')
        lines.append(f'theorem {name}_valid : ∀ e ∈ {name}, CirclePacking21.CoarseTable.{predicate} {N} e := {names[0]}_valid')
        return '\n'.join(lines)
    rows_proofs=checked_rows('hs','CirclePacking21.Table.HTable','wallOK','wallRowsOK','wallRows_sound',
                            [f'({i},{H[i]})' for i in sorted(usedH)])+'\n'+checked_rows(
                            'ds','CirclePacking21.Table.DTable','pairOK','pairRowsOK','pairRows_sound',
                            [f'(({i},{j}),{D[i][j]})' for i,j in sorted(usedD)])
    # Keep the certified entries, but use a balanced sparse integer tree
    # during each event check. Its inorder entries are exactly the rows
    # checked above; the kernel checks these equalities as well.
    def bst(rows):
        if not rows:return '.empty'
        m=len(rows)//2;k,v=rows[m]
        return f'(.node {bst(rows[:m])} {k} {v} {bst(rows[m+1:])})'
    htree=bst([(str(i),str(int(H[i]))) for i in sorted(usedH)])
    dtree=bst([(f'({i},{j})',str(int(D[i,j]))) for i,j in sorted(usedD)])
    return f"""{rows_proofs}
def hsTree : CirclePacking21.CoarseTable.SearchTree ℤ := {htree}
def dsTree : CirclePacking21.CoarseTable.SearchTree (ℤ × ℤ) := {dtree}
theorem hsTree_valid : ∀ e ∈ hsTree.entries, CirclePacking21.CoarseTable.wallOK {N} e := by
  change ∀ e ∈ hs, CirclePacking21.CoarseTable.wallOK {N} e
  exact hs_valid
theorem dsTree_valid : ∀ e ∈ dsTree.entries, CirclePacking21.CoarseTable.pairOK {N} e := by
  change ∀ e ∈ ds, CirclePacking21.CoarseTable.pairOK {N} e
  exact ds_valid
"""

def generate(root,trace,out,namespace=None,chunk_nodes=0,stream_nodes=0,cover_smoke=False,cover_chunk=None,allow_large_prefix=False,support_out=None,relax_counts=False,minimize_counts=False):
    data=json.loads(trace.read_text())
    z=load_table((root/data.get('table','bounds.npz')).resolve())
    H=z['H'];D=z['D']
    c=data['c'];n=len(c);N=data['grid']
    A=data['alpha'];T=data['tau'];P=data['pair_min']
    assert len(H)==N+1 and int(z['alpha'])==A and int(z['pair_min'])==P
    assert n+sum(c)==21 and 8<=sum(c)<=13
    assert all(c<=v[i:]+v[:i] for v in (c,c[::-1]) for i in range(n)), 'noncanonical archived composition'
    C=[[sum(c[(i+s)%n] for s in range((j-i)%n)) for j in range(n)] for i in range(n)]
    if 'count_matrix' in data:
        assert relax_counts and not data.get('cover',False)
        relaxed=data['count_matrix']
        assert len(relaxed)==n and all(len(row)==n for row in relaxed)
        assert all(type(relaxed[i][j]) is int and 0<=relaxed[i][j]<=C[i][j] for i in range(n) for j in range(n))
        C=relaxed
    stats=Counter(); usedH=set(); usedD=set(); usedPrefix=set(); cache={}
    searchH=set(); searchD=set()
    count_support={}
    constraints=[]
    assert not minimize_counts or relax_counts
    def h(i):
        assert 0<=i<=N
        usedH.add(i);return int(H[i])
    def d(i,j):
        assert 0<=i<=N and 0<=j<=N
        usedD.add((i,j));return int(D[i,j])
    def pair(l,u,i,j):
        return min(d(l[i],l[j]),d(l[i],u[j]),d(u[i],l[j]),d(u[i],u[j]))
    def search_pair(l,u,i,j):
        keys=((l[i],l[j]),(l[i],u[j]),(u[i],l[j]),(u[i],u[j]))
        searchD.update(keys)
        return min(int(D[a,b]) for a,b in keys)
    def weights(l,u):
        # The search matrix is used only to select a path. Its unused
        # entries need not be serialized or certified by Lean.
        W=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i==j:continue
                w=search_pair(l,u,i,j)
                if C[i][j]:
                    searchH.update((l[i],l[j]))
                    w=max(w,int(H[l[i]])+int(H[l[j]])+(C[i][j]-1)*A)
                W[i][j]=w-(T if j<i else 0)
        return W
    def close(l,u):
        key=tuple(l+u)
        if key in cache:return cache[key]
        W=weights(l,u);V=[r[:] for r in W]
        paths=[[[] if i==j else [j] for j in range(n)] for i in range(n)]
        cyc=None
        for s in range(n):
            for i in range(n):
                for j in range(n):
                    v=V[i][s]+V[s][j]
                    if v>V[i][j]:
                        pp=paths[i][s]+paths[s][j]
                        V[i][j]=v;paths[i][j]=pp
                        if i==j and v>0:
                            cyc=(i,pp);break
                if cyc:break
            if cyc:break
        result=(W,V,paths,cyc)
        cache[key]=result
        return result
    def witness(W,i,path,j,v,l,u):
        x=i;s=0;terms=[]
        for y in path:
            if x!=y:
                # Retain every corner queried by the actual Lean edge
                # checker, but no other edge of the closure matrix.
                w=pair(l,u,x,y)
                hx,hy=h(l[x]),h(l[y])
                if minimize_counts:terms.append((x,y,w,hx+hy,T if y<x else 0))
                if C[x][y]:
                    wall=hx+hy+(C[x][y]-1)*A
                    if wall>w:count_support[x,y]=C[x][y]
                    w=max(w,wall)
                assert w-(T if y<x else 0)==W[x][y]
            else:assert W[x][y]==0
            s+=W[x][y];x=y
        assert x==j and s==v
        stats['paths']+=1;stats['path_edges']+=len(path)
        stats['max_path']=max(stats['max_path'],len(path))
        return terms
    def vec(v):return '!['+','.join(map(str,v))+']'
    def box(l,u):return '⟨'+vec(l)+','+vec(u)+'⟩'
    def pathstr(p):return '['+','.join(map(str,p))+']'
    def fmt_rule(l,u,r):
        kind,*args=r;stats[kind]+=1
        if kind=='empty':
            i=args[0];assert u[i]<l[i];return f'(.empty {i})'
        if kind=='triangle':
            i,j=args;assert i!=j and u[i]+u[j]<P;return f'(.triangle {i} {j})'
        if kind=='outer':
            assert sum(c)*A>T;return '.outer'
        if kind=='wall':
            i=args[0];assert 2*h(l[i])+(sum(c)-1)*A>T;return f'(.wall {i})'
        if kind=='radius':
            ids=args[0];assert len(ids)==len(set(ids)) and all(u[i]<data['rad_grid'][len(ids)-1] for i in ids)
            usedPrefix.add(len(ids))
            return '(.prefixRadius {'+','.join(map(str,ids))+'})'
        if kind=='moment':
            ids=args[0];assert len(ids)==len(set(ids)) and sum(u[i]**2 for i in ids)<data['moment'][len(ids)]
            return '(.prefixMoment {'+','.join(map(str,ids))+'})'
        if kind=='cycle':
            W,V,paths,cyc=close(l,u)
            if cyc is None:
                a=0;path=list(range(1,n))+[0];v=sum(W[i][(i+1)%n] for i in range(n))
            else:
                a,path=cyc;v=V[a][a]
            assert v>0;terms=witness(W,a,path,a,v,l,u)
            if minimize_counts:constraints.append((terms,0,None))
            return f'(.cycle {a} {pathstr(path)})'
        i,reason,pl,pu=args
        assert all(a<=b<=c<=d for a,b,c,d in zip(pl,l,u,pu))
        W,V,paths,cyc=close(pl,pu);assert cyc is None
        if kind=='halfpair':
            j=reason;assert i!=j
            up=-V[j][i]+(T if j<i else 0)
            co=T-V[i][j]-(T if j<i else 0)
            assert min(up,co)<pair(l,u,i,j)
            f=up<=co;a,b=(j,i) if f else (i,j);path=paths[a][b]
            terms=witness(W,a,path,b,V[a][b],pl,pu)
            if minimize_counts:
                threshold=((T if j<i else 0) if f else T-(T if j<i else 0))-pair(l,u,i,j)
                constraints.append((terms,threshold,None))
            return f'(.halfPair {box(pl,pu)} {i} {j} {str(f).lower()} {pathstr(path)})'
        if kind=='halfwall':
            if reason[0]=='full':
                assert 2*h(l[i])+(sum(c)-1)*A>T
                return f'(.wall {i})'
            _,a,b,x,y=reason;assert x==i and {a,b}=={x,y} and C[a][b]>0
            count_support[a,b]=C[a][b]
            assert -V[b][a]+(T if b<a else 0)<h(l[x])+h(pl[y])+(C[a][b]-1)*A
            path=paths[b][a];terms=witness(W,b,path,a,V[b][a],pl,pu)
            if minimize_counts:
                constraints.append((terms,T if b<a else 0,(a,b,h(l[x])+h(pl[y]))))
            return f'(.halfWall {box(pl,pu)} {a} {b} {str(x==a).lower()} {pathstr(path)})'
        raise ValueError(r)
    it=iter(data['trace']); terminal_boxes=[]; chunks=[]
    assert not chunk_nodes or not data.get('cover',False), 'chunking currently for exclusion trees'
    def tree(l,u):
        lo,hi=l[:],u[:]
        kind,*args=next(it)
        deps=[];size=1
        def child(a,b):
            nonlocal size
            tr,sz,ds=tree(a,b)
            size+=sz;deps.extend(ds)
            return tr
        if kind=='reject':
            expr='(.reject '+fmt_rule(l,u,args[0])+')'
        elif kind=='terminal':
            assert data.get('cover',False) and any(a==b==0 for a,b in zip(l,u))
            terminal_boxes.append([l[:],u[:]])
            expr='.terminal'
        elif kind=='split':
            i,mid=args;v=u[:];v[i]=mid;w=l[:];w[i]=mid
            expr=f'(.split {i} {mid} '+child(l[:],v)+' '+child(w,u[:])+')'
        elif kind=='tighten':
            i,cut,j=args;assert i!=j and cut<=P-1-u[j]
            l[i]=cut
            expr=f'(.tighten {i} {cut} (.triangle {i} {j}) '+child(l,u)+')'
        elif kind=='origin':
            i=args[0];assert all(l[j]>=P for j in range(n) if j!=i)
            l[i]=u[i]=0
            expr=f'(.origin {i} '+child(l,u)+')'
        else:
            i,cut,r=args
            if kind=='shaveLo':
                v=u[:];v[i]=cut;rule=fmt_rule(l,v,r);l[i]=cut
            elif kind=='shaveHi':
                v=l[:];v[i]=cut;rule=fmt_rule(v,u,r);u[i]=cut
            else:raise ValueError(kind)
            expr=f'(.{kind} {i} {cut} {rule} '+child(l,u)+')'
        if chunk_nodes and size>=chunk_nodes:
            idx=len(chunks);chunks.append((lo,hi,expr,deps))
            return '.terminal',1,[idx]
        return expr,size,deps
    stream_chunks=[]
    is_cover=data.get('cover',False)
    assert cover_chunk is None or (cover_smoke and cover_chunk>=0)
    assert not cover_smoke or (is_cover and stream_nodes)
    if stream_nodes:
        assert not chunk_nodes, 'choose one replay format'
        stack=[(lo[:],hi[:]) for lo,hi in data.get('initial_stack',[([0]*n,[N]*n)])]
        assert 'initial_stack' not in data or cover_smoke
        def snapshot():return [(lo[:],hi[:]) for lo,hi in stack]
        initial=snapshot(); events=[]; accepted=[]
        smoke_start=((cover_chunk if cover_chunk is not None else next(i for i,e in enumerate(data['trace']) if e[0]=='terminal')//stream_nodes)*stream_nodes if cover_smoke else 0)
        assert smoke_start<len(data['trace'])
        for event_idx,(kind,*args) in enumerate(data['trace']):
            active=event_idx>=smoke_start
            assert stack, 'extra event after empty stack'
            l,u=stack.pop()
            if kind=='reject':
                event='(.reject '+fmt_rule(l,u,args[0])+')' if active else ''
            elif kind=='terminal':
                assert is_cover and any(a==b==0 for a,b in zip(l,u))
                terminal_boxes.append([l[:],u[:]])
                accepted.append((l[:],u[:]))
                event='.terminal'
            elif kind=='split':
                i,mid=args
                v=u[:];v[i]=mid;w=l[:];w[i]=mid
                stack.extend([(w,u[:]),(l[:],v)])
                event=f'(.split {i} {mid})'
            elif kind=='tighten':
                i,cut,j=args;assert i!=j and cut<=P-1-u[j]
                l[i]=cut;stack.append((l,u))
                event=f'(.tighten {i} {cut} (.triangle {i} {j}))'
            elif kind=='origin':
                i=args[0];assert all(l[j]>=P for j in range(n) if i!=j)
                l[i]=u[i]=0;stack.append((l,u))
                event=f'(.origin {i})'
            elif kind in ('shaveLo','shaveHi'):
                i,cut,rule=args
                if kind=='shaveLo':
                    v=u[:];v[i]=cut;rr=fmt_rule(l,v,rule) if active else '';l[i]=cut
                else:
                    v=l[:];v[i]=cut;rr=fmt_rule(v,u,rule) if active else '';u[i]=cut
                stack.append((l,u))
                event=f'(.{kind} {i} {cut} {rr})'
            else:raise ValueError(('invalid stream event',kind))
            events.append(event)
            if len(events)>=stream_nodes:
                end=snapshot()
                if active:stream_chunks.append((initial,events,end,accepted))
                if cover_smoke and active:break
                initial=end;events=[];accepted=[];cache.clear()
        else:
            if events:stream_chunks.append((initial,events,snapshot(),accepted))
        if cover_smoke:
            assert stream_chunks and (cover_chunk is not None or stream_chunks[-1][3]), 'no requested chunk found'
            stream_chunks=stream_chunks[-1:]
            terminal_boxes=[[l,u] for l,u in stream_chunks[0][3]]
        else:
            assert not stack and stream_chunks, 'incomplete stream'
        tr='.terminal' # placeholder removed from emitted source below
    else:
        tr,sz,ds0=tree([0]*n,[N]*n);assert next(it,None) is None
        if chunk_nodes:
            chunks.append(([0]*n,[N]*n,tr,ds0))
    if not cover_smoke:assert terminal_boxes==data.get('terminals',[])
    # Sparse numerical table: all queried entries are kept, others are
    # conservatively zero. Geometric certification of entries is separate.
    arr=lambda a:'#['+','.join(map(str,a))+']'
    hs='['+','.join(f'({i},{H[i]})' for i in sorted(usedH))+']'
    ds='['+','.join(f'(({i},{j}),{D[i][j]})' for i,j in sorted(usedD))+']'
    angle_tables=angle_source(N,H,D,usedH,usedD)
    # Retain precisely the prefix thresholds actually cited in the
    # certificate. Dropping unused thresholds cannot invalidate a rule.
    # No change to the search or its recorded tree.
    prefix_values=[0]+[v if i+1 in usedPrefix else 0 for i,v in enumerate(data['rad_grid'])]
    large = max(usedPrefix,default=0)>9
    geometric = N in (256,1024) and A==47477845 and T==628318531 and max(usedPrefix,default=0)<=(13 if allow_large_prefix else 9)
    if large and geometric:
        assert not is_cover, 'large prefix is for exclusion only'
    largedecl=' (hlarge : CirclePacking21.PrefixBounds.LargePrefixBounds)' if large else ''
    largearg=' hlarge' if large else ''
    prefix_cert='CirclePacking21.PrefixBounds.certified_thirteen hlarge' if large else 'CirclePacking21.PrefixBounds.certified'
    assert not relax_counts or (geometric and not is_cover and A>=0)
    if minimize_counts:
        # Exact integer slack of the actual chosen paths.  Dropping an
        # edge count can only weaken these inequalities. Every affected
        # constraint is retested; the Lean replay is still checked later.
        assert A>=0 and not is_cover
        from collections import defaultdict
        affected=defaultdict(list)
        def valid(constraint):
            terms,threshold,wall=constraint
            total=0
            for i,j,base,hij,wrap in terms:
                k=count_support.get((i,j),0)
                total+=(max(base,hij+(k-1)*A) if k else base)-wrap
            if wall is not None:
                i,j,hij=wall
                k=count_support.get((i,j),0)
                if not k:return False
                total+=hij+(k-1)*A
            return total>threshold
        for idx,(terms,threshold,wall) in enumerate(constraints):
            keys={(i,j) for i,j,_,_,_ in terms}
            if wall is not None:keys.add(wall[:2])
            for key in keys:affected[key].append(idx)
        assert all(map(valid,constraints))
        before=(len(count_support),sum(count_support.values()))
        for key in sorted(count_support,key=lambda k:(-count_support[k],len(affected[k]),k)):
            original=count_support[key]
            for k in range(original):
                count_support[key]=k
                if all(valid(constraints[idx]) for idx in affected[key]):break
            else:count_support[key]=original
        count_support={k:v for k,v in count_support.items() if v}
        assert all(map(valid,constraints))
        print('count slack minimization',before,'->',(len(count_support),sum(count_support.values())),
              'constraints',len(constraints),flush=True)
    replay_counts=[[count_support.get((i,j),0) for j in range(n)] for i in range(n)] if relax_counts else C
    source=f"""import CirclePacking21ReplayRules
import CirclePacking21NecessaryGeometry
import CirclePacking21CoarseTable
open CirclePacking21.Global CirclePacking21.ReplayRules
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CirclePacking21.PruningPilot
{angle_tables}
def counts : Fin {n} → Fin {n} → ℕ := ![{','.join(vec(row) for row in replay_counts)}]
def radGrid : Array ℤ := {arr(prefix_values)}
def moments : Array ℤ := {arr(data['moment'])}
def params : Params {n} := {{
  H := CirclePacking21.CoarseTable.fastH hsTree
  D := CirclePacking21.CoarseTable.fastD dsTree
  C := counts
  alpha := {A}
  tau := {T}
  pairMin := {P}
  m := {sum(c)}
  radGrid := fun i => radGrid[i]?.getD 0
  moment := fun i => moments[i]?.getD 0 }}
def gapWord : List ℕ := [{','.join(map(str,c))}]
theorem profile_checked : profileOK gapWord params := by decide
theorem layout_checked : layoutOK gapWord params := by decide
#print axioms profile_checked
#print axioms layout_checked
def root : Box {n} := {box([0]*n,[N]*n)}
def tree : CirclePacking21.Replay.Tree {n} (Rule {n}) := {tr}
theorem checked : CirclePacking21.Replay.verify (check params) (originOK params)
    (fun _ => false) (tightenOK params) tree root = true := by decide
theorem excluded (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P) :
    ¬ CirclePacking21.Replay.HasPoint P root :=
  exclusion params P h tree root checked
#print axioms hs_valid
#print axioms ds_valid
#print axioms checked
#print axioms excluded
end CirclePacking21.PruningPilot
"""
    if relax_counts:
        start=source.index('theorem profile_checked :')
        end=source.index('def root :',start)
        source=source[:start]+source[end:]
    if stream_nodes and not is_cover:
        start=source.index('def tree :')
        end=source.index('#print axioms hs_valid',start)
        blocks=[]
        def stack_text(st):return '['+','.join(box(l,u) for l,u in reversed(st))+']'
        for idx,(before,events,after,accepted) in enumerate(stream_chunks):
            blocks.append(f"""def streamStack{idx} : List (Box {n}) := {stack_text(before)}
def streamEvents{idx} : List (CirclePacking21.Replay.Event {n} (Rule {n})) := [{','.join(events)}]
""")
        last=len(stream_chunks)
        blocks.append(f'def streamStack{last} : List (Box {n}) := []\n')
        for idx in range(last):
            blocks.append(f"""theorem streamChecked{idx} : CirclePacking21.Replay.runEvents (check params)
    (originOK params) (fun _ => false) (tightenOK params) streamEvents{idx}
    streamStack{idx} = some streamStack{idx+1} := by decide
""")
        blocks.append(f"""theorem streamEmpty (P : (Fin {n} → ℝ) → Prop) :
    ¬ ∃ d ∈ streamStack{last}, CirclePacking21.Replay.HasPoint P d := by simp [streamStack{last}]
""")
        for idx in reversed(range(last)):
            nxt='streamEmpty P' if idx+1==last else f'streamExcluded{idx+1} P h'
            blocks.append(f"""theorem streamExcluded{idx} (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P) :
    ¬ ∃ d ∈ streamStack{idx}, CirclePacking21.Replay.HasPoint P d :=
  stream_chunk_exclusion params P h streamEvents{idx} streamStack{idx}
    streamStack{idx+1} streamChecked{idx} ({nxt})
""")
        blocks.append(f"""theorem excluded (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P) :
    ¬ CirclePacking21.Replay.HasPoint P root := by
  intro hp
  exact streamExcluded0 P h ⟨root,by simp [root,streamStack0],hp⟩
""")
        source=source[:start]+'\n'.join(blocks)+source[end:]
        source=source.replace('#print axioms checked\n','#print axioms streamChecked0\n')
        print('linear replay chunks',last,'events per chunk',stream_nodes,flush=True)

    if stream_nodes and is_cover:
        start=source.index('def tree :')
        end=source.index('#print axioms hs_valid',start)
        blocks=[]
        def stack_text(st):return '['+','.join(box(l,u) for l,u in reversed(st))+']'
        for idx,(before,events,after,accepted) in enumerate(stream_chunks):
            blocks.append(f"""def streamStack{idx} : List (Box {n}) := {stack_text(before)}
def streamEvents{idx} : List (CirclePacking21.Replay.Event {n} (Rule {n})) := [{','.join(events)}]
def streamTerminals{idx} : List (Box {n}) := {stack_text(accepted)}
""")
        last=len(stream_chunks)
        blocks.append(f'def streamStack{last} : List (Box {n}) := {stack_text(stream_chunks[-1][2])}\n')
        for idx in range(last):
            blocks.append(f"""theorem streamChecked{idx} : CirclePacking21.Replay.runCover (check params)
    (originOK params) originTerminal (tightenOK params) streamEvents{idx}
    (streamStack{idx},[]) = some (streamStack{idx+1},streamTerminals{idx}) := by decide +kernel
theorem streamOrigin{idx} : ∀ b ∈ streamTerminals{idx}, originTerminal b = true := by
  intro b hb
  simp only [streamTerminals{idx},List.mem_cons,List.not_mem_nil,or_false] at hb
""")
            nterm=len(stream_chunks[idx][3])
            if nterm==0:
                blocks[-1]=blocks[-1].split(f'theorem streamOrigin{idx}')[0]+f'theorem streamOrigin{idx} : ∀ b ∈ streamTerminals{idx}, originTerminal b = true := by simp [streamTerminals{idx}]\n'
            elif nterm==1:
                blocks[-1]+='  subst b\n  decide\n'
            else:
                blocks[-1]+='  rcases hb with '+' | '.join(['rfl']*nterm)+' <;> decide\n'
        if cover_smoke:
            blocks.append(f"""theorem checked_segment (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P)
    (hp : ∃ b ∈ streamStack0, CirclePacking21.Replay.HasPoint P b) :
    (∃ b ∈ streamStack1, CirclePacking21.Replay.HasPoint P b) ∨
      (∃ b ∈ streamTerminals0, ∃ x, InBox b x ∧ P x ∧ (∃ i : Fin {n}, x i = 0)) := by
  apply stream_chunk_cover params P _ h streamEvents0 streamStack0 streamStack1 streamTerminals0 streamChecked0
  · exact Or.inl
  · intro b hb hp'
    obtain ⟨x,hx,hP⟩ := hp'
    exact Or.inr ⟨b,hb,x,hx,hP,originTerminal_sound b x (streamOrigin0 b hb) hx⟩
  · exact hp
#print axioms checked_segment
""")
        else:
            blocks.append(f'def streamAll{last} : List (Box {n}) := []\n')
            blocks.append(f"""theorem streamCovered{last} (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P)
    (hp : ∃ d ∈ streamStack{last}, CirclePacking21.Replay.HasPoint P d) :
    ∃ d ∈ streamAll{last}, ∃ x, InBox d x ∧ P x ∧ (∃ i : Fin {n}, x i = 0) := by
  simp [streamStack{last}] at hp
""")
            for idx in reversed(range(last)):
                blocks.append(f"""def streamAll{idx} : List (Box {n}) := streamTerminals{idx} ++ streamAll{idx+1}
theorem streamCovered{idx} (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P)
    (hp : ∃ d ∈ streamStack{idx}, CirclePacking21.Replay.HasPoint P d) :
    ∃ d ∈ streamAll{idx}, ∃ x, InBox d x ∧ P x ∧ (∃ i : Fin {n}, x i = 0) := by
  apply stream_chunk_cover params P _ h streamEvents{idx} streamStack{idx}
    streamStack{idx+1} streamTerminals{idx} streamChecked{idx}
  · intro hn
    obtain ⟨d,hd,x,hx,hP,hz⟩ := streamCovered{idx+1} P h hn
    exact ⟨d,List.mem_append_right _ hd,x,hx,hP,hz⟩
  · intro d hd hp'
    obtain ⟨x,hx,hP⟩ := hp'
    exact ⟨d,List.mem_append_left _ hd,x,hx,hP,originTerminal_sound d x (streamOrigin{idx} d hd) hx⟩
  · exact hp
""")
            blocks.append(f"""def terminalBoxes : List (Box {n}) := streamAll0
theorem covered (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P)
    (hp : CirclePacking21.Replay.HasPoint P root) :
    ∃ d ∈ terminalBoxes, ∃ x, InBox d x ∧ P x ∧ (∃ i : Fin {n}, x i = 0) :=
  streamCovered0 P h ⟨root,by simp [root,streamStack0],hp⟩
#print axioms covered
""")
            # runCover prepends terminals within each chunk. Keep transfer
            # links in exactly that same order, not the original DFS order.
            terminal_boxes=[[l,u] for _,_,_,ts in stream_chunks for l,u in reversed(ts)]
        source=source[:start]+'\n'.join(blocks)+source[end:]
        source=source.replace('#print axioms checked\n','#print axioms streamChecked0\n')
        source=source.replace('#print axioms excluded','')
        print('linear cover chunks',last,'events per chunk',stream_nodes,'smoke',cover_smoke,flush=True)
    if chunk_nodes:
        start=source.index('def tree :')
        end=source.index('#print axioms hs_valid',start)
        blocks=[]
        for idx,(lo,hi,expr,deps) in enumerate(chunks):
            refs='['+','.join(f'chunkBox{j}' for j in deps)+']'
            blocks.append(f"""def chunkBox{idx} : Box {n} := {box(lo,hi)}
def chunkChildren{idx} : List (Box {n}) := {refs}
def chunkTree{idx} : CirclePacking21.Replay.Tree {n} (Rule {n}) := {expr}
theorem chunkChecked{idx} : CirclePacking21.Replay.verify (check params) (originOK params)
    (chunkTerminal chunkChildren{idx}) (tightenOK params) chunkTree{idx} chunkBox{idx} = true := by decide
theorem chunkExcluded{idx} (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P) :
    ¬ CirclePacking21.Replay.HasPoint P chunkBox{idx} := by
  apply chunk_exclusion params P h chunkChildren{idx} _ chunkTree{idx} chunkBox{idx} chunkChecked{idx}
  intro d hd
""")
            if deps:
                blocks[-1]+=f'  simp only [chunkChildren{idx},List.mem_cons,List.not_mem_nil,or_false] at hd\n'
                if len(deps)==1:
                    blocks[-1]+='  subst d\n'
                else:
                    blocks[-1]+='  rcases hd with '+' | '.join(['rfl']*len(deps))+'\n'
                blocks[-1]+='\n'.join(('  ' if len(deps)==1 else '  · ')+f'exact chunkExcluded{j} P h' for j in deps)+'\n'
            else:
                blocks[-1]+=f'  simp [chunkChildren{idx}] at hd\n'
        last=len(chunks)-1
        blocks.append(f"""theorem excluded (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P) :
    ¬ CirclePacking21.Replay.HasPoint P root :=
  chunkExcluded{last} P h
""")
        source=source[:start]+'\n'.join(blocks)+source[end:]
        source=source.replace('#print axioms checked','#print axioms chunkChecked'+str(last))
        print('bounded replay chunks',len(chunks), 'limit',chunk_nodes,flush=True)
    if is_cover and not stream_nodes:
        start=source.index('theorem checked :')
        end=source.index('#print axioms hs_valid',start)
        source=source[:start]+f"""theorem checked : CirclePacking21.Replay.verify (check params) (originOK params)
    originTerminal (tightenOK params) tree root = true := by decide
def terminalBoxes : List (Box {n}) := CirclePacking21.Replay.frontier tree root
theorem terminal_count : terminalBoxes.length = {len(terminal_boxes)} := by decide
theorem covered (P : (Fin {n} → ℝ) → Prop) (h : Necessary params P)
    (hp : CirclePacking21.Replay.HasPoint P root) :
    ∃ d ∈ terminalBoxes, ∃ x, InBox d x ∧ P x ∧
      (∃ i : Fin {n}, x i = 0) :=
  origin_cover params P h tree root checked hp
#print axioms terminal_count
#print axioms covered
"""+source[end:]
        source=source.replace('#print axioms excluded','')
    if geometric:
        if large:
            source="import CirclePacking21PrefixBridge\n"+source
        proof = f"""open LeapsInBounds LeapsInBounds.CircleInCircle
theorem root_eq : root = CirclePacking21.NecessaryGeometry.initialBox {n} {N} := by
  unfold root CirclePacking21.NecessaryGeometry.initialBox
  congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem lower_one_any (k : ℕ) (hk : 0 < k) : LowerBound k 1 := by
  intro R c hc
  exact (LeapsInBounds.Proofs.CircleInCircleBasic.center_norm_sq (hc.2.1 ⟨0,hk⟩)).1

theorem necessary_geometry{largedecl} : Necessary params (CirclePacking21.NecessaryGeometry.Feasible {N} params) := by
  apply CirclePacking21.NecessaryGeometry.necessary_of_valid {N} params
    (CirclePacking21.CoarseTable.fastH_valid {N} hsTree hsTree_valid)
    (CirclePacking21.CoarseTable.fastD_valid {N} dsTree dsTree_valid)
  · exact CirclePacking21.PruningGeometry.alpha_cert
  · exact CirclePacking21.PruningGeometry.tau_cert
  · norm_num [CirclePacking21.Table.q]
  · norm_num [params,CirclePacking21.Table.q]
  · norm_num [params,CirclePacking21.Table.q]
  · intro k hk
    interval_cases k <;> norm_num [params,moments,CirclePacking21.Table.q]
  · intro k hk hkn
    interval_cases k
"""
        for k in range(1,n+1):
            if k in usedPrefix:
                proof+=f"""    · refine ⟨(CirclePacking21.PrefixBounds.lowRad {k}:ℝ), ?_, ?_⟩
      · exact {prefix_cert} {k} (by decide) (by decide)
      · norm_num [params,radGrid,CirclePacking21.PrefixBounds.lowRad,CirclePacking21.Table.q]
"""
            else:
                proof+=f"""    · refine ⟨0, ?_, ?_⟩
      · simpa using lower_one_any {k} (by decide)
      · norm_num [params,radGrid,CirclePacking21.Table.q]
"""
        proof+=f"""theorem geometric_exclusion{largedecl} :
    ¬ CirclePacking21.Replay.HasPoint (CirclePacking21.NecessaryGeometry.Feasible {N} params) root :=
  excluded _ (necessary_geometry{largearg})
theorem original_word_exclusion{largedecl} (r : Fin {n} → ℝ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ (CirclePacking21.Table.q:ℝ)) :
    ¬ CirclePacking21.NecessaryGeometry.WordFeasible {N} gapWord
      (CirclePacking21.NecessaryGeometry.gridPoint {N} r) := by
  apply CirclePacking21.NecessaryGeometry.word_excluded {N} gapWord params profile_checked
  · rw [← root_eq]
    exact geometric_exclusion{largearg}
  · decide
  · exact hr
theorem physical_word_exclusion{largedecl} : CirclePacking21.NecessaryGeometry.PhysicalExclusion {n} gapWord :=
  CirclePacking21.NecessaryGeometry.physical_excluded {N} (by decide) gapWord (original_word_exclusion{largearg})
#print axioms physical_word_exclusion
#print axioms original_word_exclusion
#print axioms necessary_geometry
#print axioms geometric_exclusion
"""
        if relax_counts:
            old=f"""theorem necessary_geometry{largedecl} : Necessary params (CirclePacking21.NecessaryGeometry.Feasible {N} params) := by
  apply CirclePacking21.NecessaryGeometry.necessary_of_valid {N} params"""
            new=f"""theorem necessary_geometry{largedecl} (word : List ℕ)
    (hm : params.m = word.sum)
    (hc : ∀ i j : Fin {n}, params.C i j ≤ cyclicCount word i.val j.val) :
    Necessary params (CirclePacking21.NecessaryGeometry.WordFeasible {N} word) := by
  apply CirclePacking21.NecessaryGeometry.necessary_of_valid_word {N} params word hm hc (by norm_num [params])"""
            assert old in proof
            proof=proof.replace(old,new)
            proof=proof[:proof.index('theorem geometric_exclusion')]+f"""theorem physical_family_exclusion{largedecl} (word : List ℕ)
    (hm : params.m = word.sum)
    (hc : ∀ i j : Fin {n}, params.C i j ≤ cyclicCount word i.val j.val) :
    CirclePacking21.NecessaryGeometry.PhysicalExclusion {n} word := by
  apply CirclePacking21.NecessaryGeometry.physical_excluded {N} (by decide)
  intro r hr hw
  apply excluded _ (necessary_geometry{largearg} word hm hc)
  refine ⟨CirclePacking21.NecessaryGeometry.gridPoint {N} r, ?_, hw⟩
  rw [root_eq]
  exact CirclePacking21.NecessaryGeometry.gridPoint_in {N} (by decide) r hr
theorem physical_word_exclusion{largedecl} : CirclePacking21.NecessaryGeometry.PhysicalExclusion {n} gapWord :=
  physical_family_exclusion{largearg} gapWord (by decide) (by decide +kernel)
#print axioms physical_family_exclusion
#print axioms physical_word_exclusion
"""
        if cover_smoke:
            proof=proof[:proof.index('theorem geometric_exclusion :')]+f"""theorem checked_word_segment
    (hp : ∃ b ∈ streamStack0, CirclePacking21.Replay.HasPoint
      (CirclePacking21.NecessaryGeometry.WordFeasible {N} gapWord) b) :
    (∃ b ∈ streamStack1, CirclePacking21.Replay.HasPoint
      (CirclePacking21.NecessaryGeometry.WordFeasible {N} gapWord) b) ∨
    (∃ b ∈ streamTerminals0, ∃ x, InBox b x ∧
      CirclePacking21.NecessaryGeometry.WordFeasible {N} gapWord x ∧ (∃ i : Fin {n}, x i = 0)) :=
  checked_segment _ (CirclePacking21.NecessaryGeometry.word_necessary {N} gapWord params
    profile_checked necessary_geometry) hp
#print axioms checked_word_segment
"""
        elif data.get('cover',False):
            proof=proof[:proof.index('theorem geometric_exclusion :')]+f"""theorem geometric_cover
    (hp : CirclePacking21.Replay.HasPoint (CirclePacking21.NecessaryGeometry.Feasible {N} params) root) :
    ∃ d ∈ terminalBoxes, ∃ x, InBox d x ∧ CirclePacking21.NecessaryGeometry.Feasible {N} params x ∧
      (∃ i : Fin {n}, x i = 0) :=
  covered _ necessary_geometry hp
#print axioms necessary_geometry
#print axioms geometric_cover
"""
        source=source.replace("end CirclePacking21.PruningPilot",proof+"end CirclePacking21.PruningPilot")
    if is_cover and terminal_boxes and not cover_smoke:
        assert n==8 and sum(c)==13 and N==1024, 'transfer requires archived 13+8 fine grid'
        raw=np.load(root/'upper_cover'/'unique_core_boxes.npy',allow_pickle=False)
        assert raw.shape==(976,2,7)
        roots=raw.tolist()
        factor=2**25
        # Keep the archived root order: the fine-localization certificate
        # uses these same indices and scaled boxes.
        pattern=[1,2,2,2,2,2,2]
        expected=[[sum(pattern[(i+t)%7] for t in range((j-i)%7))
                   for j in range(7)] for i in range(7)]
        candidates={}
        for zero in range(8):
            keep=[i for i in range(8) if i!=zero]
            maps=[]
            for reverse in (False,True):
                order=keep[::-1] if reverse else keep
                for s in range(7):
                    e=order[s:]+order[:s]
                    if all((C[e[j]][e[i]] if reverse else C[e[i]][e[j]])==expected[i][j]
                           for i in range(7) for j in range(7)):
                        maps.append((e,reverse))
            candidates[zero]=maps
        # Inclusion is checked again in Lean. A mismatch must abort,
        # never silently discard an uncovered terminal box.
        index={}
        for j,(lo,hi) in enumerate(roots):
            index.setdefault(tuple(lo+hi),j)
        links=[]
        for lo,hi in terminal_boxes:
            found=None
            for z in range(8):
                if lo[z]!=0 or hi[z]!=0: continue
                for e,rev in candidates[z]:
                    a=[lo[i] for i in e]; b=[hi[i] for i in e]
                    j=index.get(tuple(a+b))
                    if j is None:
                        j=next((t for t,(u,v) in enumerate(roots)
                                if all(u[i]<=a[i]<=b[i]<=v[i] for i in range(7))),None)
                    if j is not None:
                        found=(z,e,rev,j); break
                if found is not None: break
            assert found is not None, ('terminal not covered by archived roots',lo,hi)
            links.append(found)
        root_text='['+','.join(box([factor*i for i in lo],[factor*i for i in hi]) for lo,hi in roots)+']'
        link_text='['+','.join('⟨'+str(z)+','+vec(e)+','+str(rev).lower()+',⟨'+str(j)+',by decide⟩⟩'
                               for z,e,rev,j in links)+']'
        transfer=f"""open CirclePacking21.NecessaryGeometry.TerminalTransfer
def fineRoots : List (Box 7) := {root_text}
def terminalLinks : List (Link fineRoots) := {link_text}
theorem transfer_checked : linksOK params fineRoots terminalBoxes terminalLinks = true := by decide
theorem terminal_transfer (d : Box 8) (hd : d ∈ terminalBoxes)
    (x : Fin 8 → ℝ) (hx : InBox d x) :
    ∃ l : Link fineRoots, linkOK params fineRoots d l ∧ x l.zero = 0 ∧
      InBox (fineRoots.get l.target) (projectedPoint x l.core) ∧
      (∀ i : Fin 7, CirclePacking21.Polar.rad (projectedPoint x l.core i) =
        CirclePacking21.CoarseTable.rad 1024 (x (l.core i))) := by
  obtain ⟨l,hl⟩ := links_sound params fineRoots terminalBoxes terminalLinks transfer_checked d hd
  exact ⟨l,hl,link_sound params fineRoots d l x hl hx⟩
#print axioms transfer_checked
#print axioms terminal_transfer
"""
        transfer+=f"""theorem terminal_feasible_transfer (d : Box 8) (hd : d ∈ terminalBoxes)
    (x : Fin 8 → ℝ) (hx : InBox d x)
    (hp : CirclePacking21.NecessaryGeometry.Feasible 1024 params x) :
    ∃ y : Fin 7 → ℝ, CirclePacking21.Polar.Feasible y ∧
      ∃ b ∈ fineRoots, InBox b y := by
  obtain ⟨l,hl,_,hb,_⟩ := terminal_transfer d hd x hx
  exact ⟨projectedPoint x l.core,projected_feasible params fineRoots d l x hl hp,
    fineRoots.get l.target,List.get_mem _ _,hb⟩
#print axioms terminal_feasible_transfer
"""
        if geometric:
            transfer+=f"""theorem fine_root_cover
    (hp : CirclePacking21.Replay.HasPoint (CirclePacking21.NecessaryGeometry.Feasible 1024 params) root) :
    ∃ y : Fin 7 → ℝ, CirclePacking21.Polar.Feasible y ∧
      ∃ b ∈ fineRoots, InBox b y := by
  obtain ⟨d,hd,x,hx,hp,_⟩ := geometric_cover hp
  exact terminal_feasible_transfer d hd x hx hp
#print axioms fine_root_cover
"""
        source=source.replace("end CirclePacking21.PruningPilot",transfer+"end CirclePacking21.PruningPilot")
    if namespace is not None:
        assert namespace.isidentifier()
        source=source.replace('CirclePacking21.PruningPilot', 'CirclePacking21.'+namespace)
    out.write_text(source)
    # Diagnostic only: a relaxed matrix preserves every checked edge
    # value when all other counts are replaced by zero. No coverage
    # claim is made until the relaxed replay and geometry bridge check.
    if support_out is not None:
        support_out.write_text(json.dumps({'word':c,'requirements':[
            [i,j,v] for (i,j),v in sorted(count_support.items())]}))
    print('path certificate:',dict(stats),'H',len(usedH),'D',len(usedD),'bytes',len(source.encode()),
          'uncompressed H',len(searchH|usedH),'uncompressed D',len(searchD|usedD))
    return usedH,usedD
if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('root',type=Path);p.add_argument('trace',type=Path);p.add_argument('out',type=Path)
    p.add_argument('--chunk-nodes',type=int,default=0)
    p.add_argument('--stream-nodes',type=int,default=0)
    p.add_argument('--cover-smoke',action='store_true')
    p.add_argument('--allow-large-prefix',action='store_true')
    p.add_argument('--cover-chunk',type=int,help='select any one original stream chunk for independent checking')
    a=p.parse_args();generate(a.root,a.trace,a.out,chunk_nodes=a.chunk_nodes,stream_nodes=a.stream_nodes,cover_smoke=a.cover_smoke,cover_chunk=a.cover_chunk,allow_large_prefix=a.allow_large_prefix)
