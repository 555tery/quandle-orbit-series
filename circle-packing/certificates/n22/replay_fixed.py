import sys,numpy as np
from pathlib import Path
p=Path(sys.argv[1]).resolve();sys.path.insert(0,str(p));from run import cpp
R='5.4397189591'
for m,k in ((12,10),(13,9)):
 cs=np.load(p/f'classes_22_{m}_{k}.npy')
 for g in ([256,512,1024] if m==12 else [256,512,1024,2048]):
  label='progress' if g==256 else 'refined';f=p/f'{label}_22_{R}_{g}_{m}_{k}.npz'
  assert f.is_file(),f
  if g==256 and '--full' not in sys.argv: continue
  a=np.load(f);o=a['out'];bud=a['budget'];mode=a['mode'];z=np.load(p/f'tables_22_{R}_{g}.npz'); args=[z[x] for x in ('H','D','alpha','tau','pm','mo','rad')]
  expected={(12,256):(14938,105320280),(12,512):(19,8997627),(12,1024):(3,1365815),(13,256):(11410,13490423),(13,512):(5,1173155),(13,1024):(2,664490),(13,2048):(2,549000)}
  assert (int((o[:,0]>=0).sum()),int(o[o[:,0]>=0,0].sum()))==expected[(m,g)]
  for b,md in set(zip(bud[o[:,0]>=0],mode[o[:,0]>=0])):
   ix=np.where((o[:,0]>=0)&(bud==b)&(mode==md))[0]; result=cpp(cs[ix],*args,int(b),int(md)); assert np.array_equal(result,o[ix]),(m,g,b,md,ix[np.any(result!=o[ix],axis=1)])
  print('matched',m,g,'classes',int((o[:,0]>=0).sum()),'nodes',int(o[o[:,0]>=0,0].sum()),flush=True)
