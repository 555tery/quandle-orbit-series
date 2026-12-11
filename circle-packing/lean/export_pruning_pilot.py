"""Exact event trace for a selected archived propagation class.
Default is the original 10+11 pilot. Modes 0, 1 and 2 use the archived rules.
Run with extracted n21_phase directory and output JSON path.
The second pass interprets the events and validates every proposed cut.
The Lean geometric obligations are not discharged by this Python replay.
"""
import numpy as np, json, hashlib, sys
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import math, argparse
p=argparse.ArgumentParser()
p.add_argument('root',type=Path);p.add_argument('output',type=Path)
p.add_argument('--batch',default='batch_10_11_3000.npz')
p.add_argument('--row',type=int,default=0)
p.add_argument('--table',default='bounds.npz')
p.add_argument('--mode',type=int,choices=(0,1,2),default=1)
p.add_argument('--max-nodes',type=int,default=100000)
p.add_argument('--max-prefix',type=int,default=14)
p.add_argument('--count-matrix',type=Path,help='relaxed directed count matrix for an entire family; exclusion only')
p.add_argument('--cover',action='store_true',help='retain only terminal boxes with a certified origin; never count them as exclusions')
p.add_argument('--original-cover',action='store_true',help='instrument archived upper_cover/leaves.py rather than reconstruct its search')
opt=p.parse_args()
if opt.original_cover:
 assert opt.cover and opt.mode==0 and opt.table=='upper_cover/bounds_fine.npz'
 assert opt.batch=='upper_cover/terminal_boxes.npz' and opt.max_prefix>=8
root=opt.root;z=np.load(root/opt.table);H=list(map(int,z['H']));D=[list(map(int,r)) for r in z['D']];A=int(z['alpha']);P=int(z['pair_min']);M=list(map(int,z['moment']));T=628318531;N=len(H)-1
oldQ=F('4.2523174750')-4/F('4.2523174750')
if opt.original_cover:
 oldQ=F('4.2523174751')-4/F('4.2523174751')
R=[math.ceil(F(x)*N/oldQ) for x in ('0','1','1.1547','1.4142','1.7013','2','2','2.3047','2.6131','2.8130','2.9238','3.0296','3.2360','3.3284')]
batch=np.load(root/opt.batch); c=list(map(int,batch['compositions'][opt.row]));k=len(c);m=sum(c)
C=[[sum(c[(i+t)%k] for t in range((j-i)%k)) for j in range(k)] for i in range(k)]
if opt.count_matrix:
 assert not opt.cover and not opt.original_cover
 relaxed=json.loads(opt.count_matrix.read_text())
 assert len(relaxed)==k and all(len(row)==k for row in relaxed)
 assert all(type(relaxed[i][j]) is int and 0<=relaxed[i][j]<=C[i][j] for i in range(k) for j in range(k))
 C=relaxed
def matrix(l,u):
 w=[[0]*k for _ in range(k)]
 for i in range(k):
  for j in range(k):
   if i==j:continue
   d=min(D[l[i]][l[j]],D[l[i]][u[j]],D[u[i]][l[j]],D[u[i]][u[j]])
   if C[i][j]:d=max(d,H[l[i]]+H[l[j]]+(C[i][j]-1)*A)
   w[i][j]=d-(T if j<i else 0)
 return w
def closed(w):
 for s in range(k):
  for i in range(k):
   for j in range(k):w[i][j]=max(w[i][j],w[i][s]+w[s][j])
   if w[i][i]>0:return False
 return True
def base_bad(l,u):
 if any(a>b for a,b in zip(l,u)):return ['empty',next(i for i in range(k) if l[i]>u[i])]
 if m*A>T:return ['outer']
 ids=sorted(range(k),key=lambda i:u[i]);s=0
 for j,i in enumerate(ids):
  s+=u[i]**2
  if j<opt.max_prefix and j<len(R) and u[i]<R[j]:return ['radius',ids[:j+1]]
  if s<M[j+1]:return ['moment',ids[:j+1]]
 if u[ids[0]]+u[ids[1]]<P:return ['triangle',*ids[:2]]
 for i in range(k):
  if 2*H[l[i]]+(m-1)*A>T:return ['wall',i]
 return None
def limits(l,u):
 w=matrix(l,u)
 if sum(w[i][(i+1)%k] for i in range(k))>0:return None
 if not closed(w):return None
 upper=[[0]*k for _ in range(k)];hu=[(T-(m-1)*A)//2]*k;why=[['full',i] for i in range(k)]
 for i in range(k):
  for step in range(1,k):
   j=(i+step)%k;up=-w[j][i]+(T if j<i else 0)
   upper[i][j]=min(up,T-w[i][j]-(T if j<i else 0))
   if C[i][j]:
    for a,b in ((i,j),(j,i)):
     h=up-(C[i][j]-1)*A-H[l[b]]
     if h<hu[a]:hu[a]=h;why[a]=['chain',i,j,a,b]
 return w,upper,hu,why
def half_bad(i,a,b,l,u,par,lim):
 w,upper,hu,why=lim
 if H[a]>hu[i]:return ['halfwall',i,why[i],*par]
 for j in range(k):
  if j==i:continue
  if b+u[j]<P:return ['triangle',i,j]
  if min(D[a][l[j]],D[a][u[j]],D[b][l[j]],D[b][u[j]])>upper[i][j]:return ['halfpair',i,j,*par]
 return None
E=[];stats=Counter();terminals=[];cap=N
while cap>0 and 2*H[cap-1]+(m-1)*A>T:cap-=1
# The last decrement checked H[cap]; reject the entire closed high half.
# This records the archived initial cap as a checked transition.
if cap<N:
 assert 2*H[cap]+(m-1)*A>T
 for i in range(k):E.append(['shaveHi',i,cap,['wall',i]])
def search(l,u):
 stats['nodes']+=1
 assert stats['nodes']<=opt.max_nodes,'search budget exhausted, no certificate emitted'
 for _ in range(5 if opt.mode==2 else 3 if opt.mode==1 else 1):
  for i in range(k):
   j=min((j for j in range(k) if j!=i),key=lambda j:u[j]);v=P-1-u[j]
   if v>l[i]:E.append(['tighten',i,v,j]);l[i]=v
  bad=base_bad(l,u)
  if bad and bad[0]=='empty':E.append(['reject',bad]);return
  for i in range(k):
   if u[i]>0 and all(l[j]>=P for j in range(k) if j!=i):
    E.append(['origin',i]);l[i]=u[i]=0;break
  bad=base_bad(l,u)
  if bad:E.append(['reject',bad]);return
  par=[l[:],u[:]];lim=limits(*par)
  if lim is None:E.append(['reject',['cycle']]);return
  stats['closures']+=1;change=False
  if opt.mode==0:break
  for i in range(k):
   if u[i]-l[i]<=1:continue
   mid=(l[i]+u[i])//2
   a=half_bad(i,l[i],mid,l,u,par,lim);b=half_bad(i,mid,u[i],l,u,par,lim)
   if a and b:
    E.append(['split',i,mid]);E.append(['reject',a]);E.append(['reject',b]);return
   if a:
    if opt.mode==2:
     left,right=mid,u[i]
     while right-left>1:
      x=(left+right)//2
      if half_bad(i,l[i],x,l,u,par,lim):left=x
      else:right=x
     mid=left
     a=half_bad(i,l[i],mid,l,u,par,lim);assert a
    E.append(['shaveLo',i,mid,a]);l[i]=mid;change=True;stats['shaves']+=1
   elif b:
    if opt.mode==2:
     left,right=l[i],mid
     while right-left>1:
      x=(left+right)//2
      if half_bad(i,x,u[i],l,u,par,lim):right=x
      else:left=x
     mid=right
     b=half_bad(i,mid,u[i],l,u,par,lim);assert b
    E.append(['shaveHi',i,mid,b]);u[i]=mid;change=True;stats['shaves']+=1
  if not change:break
 i=max(range(k),key=lambda i:u[i]-l[i])
 if u[i]-l[i]<=1:
  assert opt.cover and any(a==b==0 for a,b in zip(l,u)), 'unresolved terminal'
  E.append(['terminal']);stats['terminal']+=1;return
 mid=(l[i]+u[i])//2;E.append(['split',i,mid]);v=u[:];v[i]=mid;w=l[:];w[i]=mid
 search(l[:],v);search(w,u[:])
if opt.original_cover:
 # Instrument the pinned original code, not a new search algorithm.
 # The original stack processes the right child first. The event format
 # processes the left child first; only the serialized order changes.
 import importlib.util,inspect,textwrap
 spec=importlib.util.spec_from_file_location('original_n21_leaves',root/'upper_cover'/'leaves.py')
 mod=importlib.util.module_from_spec(spec);sys.modules[spec.name]=mod;spec.loader.exec_module(mod)
 src=textwrap.dedent(inspect.getsource(mod.search.py_func))
 src=src[src.index('def search('):].replace('def search(','def traced_search(',1)
 def replace_once(old,new):
  global src
  assert src.count(old)==1, ('original source changed',old)
  src=src.replace(old,new,1)
 replace_once('if i!=j:lo[i]=max(lo[i],pair_min-1-hi[j])',
              'if i!=j:\n     v=pair_min-1-hi[j]\n     if v>lo[i]: recorded.append(["tighten",i,int(v),j]);lo[i]=v')
 replace_once('if np.any(lo>hi):rejected+=1;continue',
              'if np.any(lo>hi):recorded.append(["reject",base_bad(lo.tolist(),hi.tolist())]);rejected+=1;continue')
 replace_once('if good and hi[i]>0:lo[i]=0;hi[i]=0;break',
              'if good and hi[i]>0:recorded.append(["origin",i]);lo[i]=0;hi[i]=0;break')
 replace_once('if not check(c,lo,hi,H,D,alpha,tau,pair_min,moment):rejected+=1;continue',
              'if not check(c,lo,hi,H,D,alpha,tau,pair_min,moment):\n   reason=base_bad(lo.tolist(),hi.tolist()) or ["cycle"]\n   recorded.append(["reject",reason]);rejected+=1;continue')
 replace_once('terminal+=1;continue','recorded.append(["terminal"]);terminal+=1;continue')
 replace_once('mid=(lo[i]+hi[i])//2','mid=(lo[i]+hi[i])//2;recorded.append(["split",int(i),int(mid)])')
 recorded=[]
 env=dict(vars(mod));env.update(recorded=recorded,base_bad=base_bad)
 exec(compile(src,str(root/'upper_cover'/'leaves.py')+' (instrumented)','exec'),env)
 boxes,visited,rejected,terminal,top,original_cap,depth=env['traced_search'](
    np.array(c,dtype=np.int64),z['H'],z['D'],A,T,P,z['moment'],opt.max_nodes)
 assert top==0 and len(boxes)==terminal and original_cap==cap
 saved=batch['boxes_'+str(opt.row)]
 key=lambda b:sorted(tuple(np.asarray(x).ravel().tolist()) for x in b)
 assert key(boxes)==key(saved),'instrumented original terminal boxes differ from archive'
 old=iter(recorded)
 def reorder():
  e=next(old);kind=e[0]
  if kind in ('reject','terminal'):return [e]
  if kind=='split':
   right=reorder();left=reorder()
   return [e]+left+right
  return [e]+reorder()
 E.extend(reorder());assert next(old,None) is None
 stats.update(nodes=int(visited),terminal=int(terminal),original_rejected=int(rejected))
else:
 search([0]*k,[cap]*k)
it=iter(E);counts=Counter();cache={}
def subbox(l,u,a,b):return all(x<=y<=z<=w for x,y,z,w in zip(a,l,u,b))
def reject(l,u,r):
 kind,*args=r
 if kind=='empty':return l[args[0]]>u[args[0]]
 if kind=='outer':return m*A>T
 if kind=='triangle':i,j=args;return i!=j and u[i]+u[j]<P
 if kind=='radius':ids=args[0];return len(set(ids))==len(ids) and len(ids)<=opt.max_prefix and all(u[i]<R[len(ids)-1] for i in ids)
 if kind=='moment':ids=args[0];return len(set(ids))==len(ids) and sum(u[i]**2 for i in ids)<M[len(ids)]
 if kind=='wall':return 2*H[l[args[0]]]+(m-1)*A>T
 if kind=='cycle':return not closed(matrix(l,u))
 if kind in ('halfwall','halfpair'):
  i,reason,pl,pu=args;assert subbox(l,u,pl,pu)
  key=tuple(pl+pu)
  if key not in cache:cache[key]=limits(pl,pu)
  W,up,hu,why=cache[key]
  if kind=='halfwall':
   if reason[0]=='full':return H[l[i]]>(T-(m-1)*A)//2
   _,a,b,x,y=reason
   assert x==i and {x,y}=={a,b} and C[a][b]>0
   return H[l[i]]>-W[b][a]+(T if b<a else 0)-(C[a][b]-1)*A-H[pl[y]]
  j=reason;return min(D[l[i]][l[j]],D[l[i]][u[j]],D[u[i]][l[j]],D[u[i]][u[j]])>min(-W[j][i]+(T if j<i else 0),T-W[i][j]-(T if j<i else 0))
 raise ValueError(r)
def verify(l,u):
 e=next(it);kind,*args=e;counts[kind]+=1
 if kind=='reject':assert reject(l,u,args[0]),(l,u,e);counts['reason_'+args[0][0]]+=1;return
 if kind=='terminal':
  assert opt.cover and any(a==b==0 for a,b in zip(l,u)) and max(b-a for a,b in zip(l,u))<=1
  terminals.append([l[:],u[:]]);return
 if kind=='split':i,mid=args;v=u[:];v[i]=mid;w=l[:];w[i]=mid;verify(l[:],v);verify(w,u[:]);return
 if kind=='tighten':i,cut,j=args;assert i!=j and cut<=P-1-u[j];l[i]=cut
 elif kind=='origin':i=args[0];assert all(l[j]>=P for j in range(k) if i!=j);l[i]=u[i]=0
 elif kind=='shaveLo':i,cut,r=args;v=u[:];v[i]=cut;assert reject(l,v,r);l[i]=cut;counts['reason_'+r[0]]+=1
 elif kind=='shaveHi':i,cut,r=args;v=l[:];v[i]=cut;assert reject(v,u,r);u[i]=cut;counts['reason_'+r[0]]+=1
 else:raise ValueError(e)
 verify(l,u)
verify([0]*k,[N]*k);assert next(it,None) is None
if opt.original_cover:
 assert key(terminals)==key(saved), 'certificate terminal frontier differs from archive'
out={'c':c,'table':opt.table,'batch':opt.batch,'row':opt.row,'mode':opt.mode,'cap':cap,'grid':N,'scale':10**8,'alpha':A,'tau':T,'pair_min':P,'moment':M,'rad_grid':R,'trace':E,'cover':opt.cover,'terminals':terminals,'counts':dict(counts),'stats':dict(stats),'original_cover':opt.original_cover}
if opt.count_matrix:out['count_matrix']=C
p=opt.output;p.write_text(json.dumps(out,separators=(',',':'))+'\n')
print('archived',batch['results'][opt.row].tolist() if 'results' in batch else {'terminal':len(saved)},'replay',dict(stats),'events',len(E),'counts',dict(counts),'sha256',hashlib.sha256(p.read_bytes()).hexdigest())
