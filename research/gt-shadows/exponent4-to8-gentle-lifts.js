// Run with Node.js. Exact modular arithmetic; no randomness or dependencies.
const result = (()=>{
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
const words=[[],[2,1,-2,1,1,2,2,2,1,-2,-2,-2,-1,-1,-1,-1],[2,1,1,-2,-1,2,2,1,-2,-2,-1,-1],[2,1,-2,-1,2,1,-2,-1,2,2,1,1,-2,-2,-1,-1],[1,1,1,2,2,2,1,-2,-2,-2,-1,-1,-1,-1],[1,2,1,-2,-1,2,2,1,-2,-2,-1,-1],[1,2,2,1,2,1,-2,-2,-2,-1,-1,-1],[2,1,-2,-1,2,2,1,1,-2,-2,-1,-1]];
const a4=algebra(4),a8=algebra(8);const R4=basis(a4.relations,4,a4.D),R8=basis(a8.relations,8,a8.D);
const embed=(v,off,scale=1)=>{let a=new Uint8Array(a8.D*2+a4.D);for(let i=0;i<v.length;i++)a[off+i]=v[i]*scale;return a};
const project=v=>{let r=new Uint8Array(a4.D);for(let i=0;i<v.length;i++){let b=i>=a8.N?a4.N:0,x=i%a8.N,j=a4.idx(Math.floor(x/8),x%8)+b;r[j]=(r[j]+v[i])%4;}return r};
const rels=[...R8.all.map(v=>embed(v,0)),...R8.all.map(v=>embed(v,a8.D)),...R4.all.map(v=>embed(v,2*a8.D,2))];
const results=[];
for(let m=0;m<8;m++){
  const {x,y,z,conjc,mult,pow,elem}=a8;
  const cyc=(fx,fy,fz)=>mult(mult(mult(mult(mult(pow(x,m),fz),pow(z,m)),fy),pow(y,m)),fx).v;
  const b=cyc(elem(),elem(),elem()), gen=[];
  for(let i=0;i<8;i++)for(let j=0;j<8;j++){
    let f=conjc(i,j),fs=conjc(i,j,y,x),fy=conjc(i,j,y,z),fz=conjc(i,j,z,x);
    let s=mult(f,fs).v, c=cyc(f,fy,fz), p=project(f.v), row=embed(s,0);
    for(let q=0;q<a8.D;q++)row[a8.D+q]=(c[q]-b[q]+8)&7;
    for(let q=0;q<a4.D;q++)row[2*a8.D+q]=2*p[q];
    gen.push(row);
  }
  const B=basis([...rels,...gen],8,2*a8.D+a4.D);
  const targetWords=(m%4===0||m%4===3)?[0,1,2,3]:[4,5,6,7];
  const checks=targetWords.map(i=>{let t=embed(Uint8Array.from(b,x=>(8-x)&7),a8.D);let v=a4.evalw(words[i]).v;for(let j=0;j<v.length;j++)t[2*a8.D+j]=2*v[j];return {i,lifts:B.contains(t)}});
  results.push({m,rank:B.rank,checks});
}
const orderControls=[];for(const a of [a4,a8]){const n=a.n,R=n===4?R4:R8,gens=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)gens.push(a.conjc(i,j).v);const S=basis([...R.all,...gens],n,a.D);const log=b=>b.rank.reduce((s,v,i)=>s+(Math.log2(n)-i)*v,0);orderControls.push({n,rankR:R.rank,rankS:S.rank,derivedLog2:log(S)-log(R)});}return {rank4:R4.rank,rank8:R8.rank,results,orderControls};

})();
console.log(JSON.stringify(result,null,2));
