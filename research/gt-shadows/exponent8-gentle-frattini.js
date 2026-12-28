// Run with Node.js. Independent exact modular arithmetic and group computations.
const result=(()=>{
function algebra(n) {
  const N=n*n, D=2*N, M=n;
  const idx=(i,j)=>((i%n+n)%n)*n+(j%n+n)%n;
  const add=(a,b)=>idx(Math.floor(a/n)+Math.floor(b/n),a%n+b%n);
  const neg=a=>idx(-Math.floor(a/n),-a%n);
  const shifts=Array.from({length:N},(_,a)=>Int16Array.from({length:D},(_,i)=>(i>=N?N:0)+add(a,i%N)));
  const vec=()=>new Uint8Array(D);
  const elem=(a=0,v=vec())=>({a,v});
  const mult=(g,h)=>{let v=Uint8Array.from(g.v),sh=shifts[g.a];for(let i=0;i<D;i++)v[sh[i]]=(v[sh[i]]+h.v[i])%n;return elem(add(g.a,h.a),v)};
  const inv=g=>{let a=neg(g.a), v=vec(),sh=shifts[a];for(let i=0;i<D;i++)v[sh[i]]=(n-g.v[i])%n;return elem(a,v)};
  const pow=(g,k)=>{if(k<0)return pow(inv(g),-k);let r=elem();while(k){if(k&1)r=mult(r,g);g=mult(g,g);k>>=1;}return r};
  const conj=(g,h)=>mult(mult(g,h),inv(g));
  const comm=(g,h)=>mult(mult(mult(g,h),inv(g)),inv(h));
  let xv=vec(),yv=vec();xv[0]=1;yv[N]=1;const x=elem(n,xv),y=elem(1,yv),z=inv(mult(x,y)),c=comm(x,y);
  const evalw=(word,g=x,h=y)=>{let r=elem();for(let i of word)r=mult(r,i===1?g:i===2?h:i===-1?inv(g):inv(h));return r};
  const conjc=(i,j,g=x,h=y)=>conj(mult(pow(g,i),pow(h,j)),comm(g,h));
  const relations=[];
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const a=idx(i,j),v=pow(mult(pow(x,i),pow(y,j)),n).v;
    for(let b=0;b<N;b++){
      let row=vec();for(let q=0;q<D;q++)row[shifts[b][q]]=v[q];
      relations.push(row);
      row=vec();let s=b;
      for(let k=0;k<n;k++){let sh=shifts[s];for(let q=0;q<D;q++)if(c.v[q])row[sh[q]]=(row[sh[q]]+c.v[q])%n;s=add(s,a);}
      relations.push(row);
    }
  }
  return {n,N,D,idx,x,y,z,c,elem,mult,inv,pow,conjc,evalw,relations};
}
// Exact echelon recursion over Z/2^k. Save embedded rows at each stage as a generating set.
function basis(rows,mod,D){
  rows=rows.filter(r=>r.some(x=>x!==0)).map(r=>Uint8Array.from(r));
  const levels=[], all=[];let scale=1, active=Array.from({length:D},(_,i)=>i);
  while(mod>1){
    let pivots=[],pos=0,mask=mod-1;
    for(let col of active){
      let j=pos;while(j<rows.length&&!(rows[j][col]&1))j++;
      if(j===rows.length)continue;
      [rows[pos],rows[j]]=[rows[j],rows[pos]];
      let p=rows[pos],u=p[col],inv=u;for(let i=0;i<mod;i++)if((i*u)%mod===1){inv=i;break;}
      for(let k=0;k<D;k++)p[k]=(p[k]*inv)&mask;
      for(let t=pos+1;t<rows.length;t++){let r=rows[t],a=r[col];if(!a)continue;for(let k=0;k<D;k++)r[k]=(r[k]-a*p[k])&mask;}
      pivots.push({col,row:p});all.push(Uint8Array.from(p,x=>x*scale));pos++;
    }
    const used=new Set(pivots.map(p=>p.col));active=active.filter(c=>!used.has(c));
    const odds=rows.slice(pos).some(r=>r.some(x=>x&1));if(odds)throw Error('non-even remaining');
    levels.push({mod,pivots});
    rows=rows.slice(pos).filter(r=>r.some(x=>x)).map(r=>Uint8Array.from(r,x=>x>>1));mod>>=1;scale<<=1;
  }
  const contains=(vec)=>{let r=Uint8Array.from(vec);for(let l of levels){const mask=l.mod-1;for(let {col,row} of l.pivots){const a=r[col];if(a)for(let k=0;k<D;k++)r[k]=(r[k]-a*row[k])&mask;}if(r.some(x=>x&1))return false;r=Uint8Array.from(r,x=>x>>1);}return true;};
  return {levels,all,contains,rank:levels.map(l=>l.pivots.length)};
}

const a=algebra(8),D=a.D, N=a.N, R=basis(a.relations,8,D);
function addv(u,v,s=1){return Uint8Array.from(u,(x,i)=>(x+s*v[i])&7)}
function canonical(v){let r=Uint8Array.from(v),s='';for(const l of R.levels){const mask=l.mod-1;for(const {col,row} of l.pivots){const a=r[col];if(a)for(let k=0;k<D;k++)r[k]=(r[k]-a*row[k])&mask;}s+=Array.from(r,x=>x&1).join('');r=Uint8Array.from(r,x=>x>>1);}return s;}
function embed(v,off){let r=new Uint8Array(2*D);r.set(v,off);return r;}
function nullspaceWithLabels(rows,labels,mod,D){
  rows=rows.map((r,i)=>({r:Uint8Array.from(r),f:Uint8Array.from(labels[i])}));let active=Array.from({length:D},(_,i)=>i), out=[];
  while(mod>1){
    let pos=0,mask=mod-1,used=new Set();
    for(let col of active){let j=pos;while(j<rows.length&&!(rows[j].r[col]&1))j++;if(j===rows.length)continue;
      [rows[pos],rows[j]]=[rows[j],rows[pos]];let p=rows[pos],u=p.r[col],iv=u;for(let i=0;i<mod;i++)if((i*u)%mod===1){iv=i;break;}
      for(let k=0;k<D;k++)p.r[k]=(p.r[k]*iv)&mask;p.f=Uint8Array.from(p.f,x=>(x*iv)&7);
      if(mod!==8)out.push(Uint8Array.from(p.f,x=>(x*mod)&7));
      for(let j=pos+1;j<rows.length;j++){let v=rows[j],b=v.r[col];if(!b)continue;for(let k=0;k<D;k++)v.r[k]=(v.r[k]-b*p.r[k])&mask;v.f=addv(v.f,p.f,-b)}
      used.add(col);pos++;
    }
    active=active.filter(c=>!used.has(c));
    let rem=[];for(let z of rows.slice(pos)){if(z.r.some(x=>x&1))throw Error('odd remainder');if(z.r.some(x=>x)){z.r=Uint8Array.from(z.r,x=>x>>1);rem.push(z)}else out.push(z.f)}
    rows=rem;mod>>=1;
  }
  out.push(...rows.map(z=>z.f));return out;
}
// Solve affine systems with output/label row augmentation. Return one concrete f for m=2.
function solveLabels(rows,labels,mod,D,target){
  rows=rows.map((r,i)=>({r:Uint8Array.from(r),f:Uint8Array.from(labels[i])}));let active=Array.from({length:D},(_,i)=>i), v=Uint8Array.from(target), f=new Uint8Array(a.D);
  while(mod>1){let pos=0,mask=mod-1,used=new Set();
    for(let col of active){let j=pos;while(j<rows.length&&!(rows[j].r[col]&1))j++;if(j===rows.length)continue;
      [rows[pos],rows[j]]=[rows[j],rows[pos]];let p=rows[pos],u=p.r[col],iv=u;for(let i=0;i<mod;i++)if((i*u)%mod===1){iv=i;break;}
      for(let k=0;k<D;k++)p.r[k]=(p.r[k]*iv)&mask;p.f=Uint8Array.from(p.f,x=>(x*iv)&7);
      let c=v[col];if(c){for(let k=0;k<D;k++)v[k]=(v[k]-c*p.r[k])&mask;f=addv(f,p.f,c)}
      for(let j=pos+1;j<rows.length;j++){let z=rows[j],b=z.r[col];if(!b)continue;for(let k=0;k<D;k++)z.r[k]=(z.r[k]-b*p.r[k])&mask;z.f=addv(z.f,p.f,-b)}
      used.add(col);pos++;
    }
    active=active.filter(c=>!used.has(c));
    if(v.some(x=>x&1))return null;v=Uint8Array.from(v,x=>x>>1);
    rows=rows.slice(pos).filter(z=>z.r.some(x=>x)).map(z=>({r:Uint8Array.from(z.r,x=>x>>1),f:z.f}));mod>>=1;
  }return f;
}
const rels=[...R.all.map(v=>embed(v,0)),...R.all.map(v=>embed(v,D))], zero=()=>new Uint8Array(D);
function equations(m){
  const {x,y,z,conjc,mult,pow,elem}=a;
  const cyc=(fx,fy,fz)=>mult(mult(mult(mult(mult(pow(x,m),fz),pow(z,m)),fy),pow(y,m)),fx).v;
  const b=cyc(elem(),elem(),elem()), gen=[], labels=rels.map(zero);
  for(let i=0;i<8;i++)for(let j=0;j<8;j++){
    let f=conjc(i,j),fs=conjc(i,j,y,x),fy=conjc(i,j,y,z),fz=conjc(i,j,z,x);
    let s=mult(f,fs).v,c=cyc(f,fy,fz), row=embed(s,0);
    for(let q=0;q<D;q++)row[D+q]=(c[q]-b[q]+8)&7;
    gen.push(row);labels.push(f.v);
  }return {rows:[...rels,...gen],labels,target:embed(Uint8Array.from(b,x=>(8-x)&7),D)};
}
const e0=equations(0), kPool=nullspaceWithLabels(e0.rows,e0.labels,8,2*D), e2=equations(2), hf=solveLabels(e2.rows,e2.labels,8,2*D,e2.target);
if(!hf)throw Error('m2 empty');
const {x,y,elem,pow,inv,mult}=a;
const shift=(a0,i)=>{let b=i%N;return (i>=N?N:0)+a.idx(Math.floor(a0/8)+Math.floor(b/8),a0%8+b%8)};
function action(m,f,g){let L=2*m+1,fx=pow(x,L).v,fy=mult(mult(inv(elem(0,f)),pow(y,L)),elem(0,f)).v, out=zero();for(let i=0;i<D;i++){let c=g[i];if(c){let u=i%N, pos=a.idx(Math.floor(u/8)*L,(u%8)*L), v=i>=N?fy:fx;for(let j=0;j<D;j++)if(v[j]){let k=shift(pos,j);out[k]=(out[k]+c*v[j])&7}}}return out}
const identity={m:0,f:zero()}, mulH=(g,h)=>({m:(g.m+h.m+2*g.m*h.m)%8,f:addv(g.f,action(g.m,g.f,h.f))});
const eq=(g,h)=>g.m===h.m&&canonical(g.f)===canonical(h.f);
const invH=g=>{let m=0;while(((g.m+m+2*g.m*m)%8)!==0)m++; // invert action by exponent search: group order 2^17
let t=identity,b=g,k=131071;while(k){if(k&1)t=mulH(t,b);b=mulH(b,b);k>>=1;}if(!eq(mulH(g,t),identity))throw Error('bad inverse');return t};
const key=g=>g.m+':'+canonical(g.f);
function generatedAbelian(gens){let set=new Map([[key(identity),identity]]);for(let g of gens){const k=key(g);if(set.has(k))continue;let orig=[...set.values()], t=g;while(!set.has(key(t))){for(let h of orig){let y=mulH(h,t);set.set(key(y),y);}t=mulH(t,g);if(set.size>16384)throw Error('over large');}}return set}
const gens=[],sizes=[];let K=generatedAbelian(gens);for(let f of kPool){let g={m:0,f};if(K.has(key(g)))continue;gens.push(g);K=generatedAbelian(gens);sizes.push(K.size);if(K.size===16384)break}
if(K.size!==16384)throw Error('wrong K order '+K.size);
for(let g of gens)for(let h of gens)if(!eq(mulH(g,h),mulH(h,g)))throw Error('K nonabelian');
const c={m:7,f:zero()}, h={m:2,f:hf}, ci=invH(c), hi=invH(h),comm=(x,y)=>mulH(mulH(mulH(invH(x),invH(y)),x),y);const ps=[];
for(let g of gens){ps.push(mulH(g,g),comm(g,h),comm(g,c));}
ps.push(comm(h,c),mulH(mulH(h,h),mulH(h,h)));
const P=generatedAbelian(ps);
return {nullRows:kPool.length,K:K.size,sizes,P:P.size,gens:gens.map(g=>Array.from(g.f)),h:Array.from(h.f),generatorCount:Math.log2(131072/(P.size*2))};

})();
console.log(JSON.stringify({nullRows:result.nullRows,K:result.K,sizes:result.sizes,P:result.P,generatorCount:result.generatorCount,gens:result.gens,h:result.h},null,2));
