"use strict";
// Standalone finite checks, 14 Dec 2026. Node.js >= 18, no dependencies or network.
// Output: C-203 acceptance counters (none allowed), C-204 [n,relations,pivots+,exponent],
// C-211 multipliers, C-223 translated norms and test functional,
// C-225 [mode,rows,pivots+,length], C-228 [p,n,b,ranks], C-236 [p,k,rows,cols,nullity].
// In pivots+, final element counts the surviving unconstrained coordinates.
// V single rank
const check203 = () => {
 const words=['AbCaEcAeBaDbAdEaBe','AbAeAcEbCbAbCbEcAe','ABcaCEacECdeBAbbDDed','AAbeBCdaCEabDBccEDed','ACdaEEaeDBcdCDecBAbb'];
 let rows=[];
 function parts(tr,p){let n=tr.length,m=n+1;
   for(let h=0;h<n;h++){let cost=Array(n+1).fill(n+1);cost[0]=0;
      for(let j=0;j<n;j++){if(cost[j]>=m)continue;
        for(let l=1;l<=5*p&&j+l<=n;l++){if(l>1){let u=h+j+l-2;if(!tr[u%n]||(l>p+1&&tr[u%n]!==tr[(u-p)%n]))break}
           cost[j+l]=Math.min(cost[j+l],cost[j]+1)
        }}m=Math.min(m,cost[n]);
   }return m
 }
 for(let w of words){let x=Array.from(w,c=>c.toLowerCase().charCodeAt(0)-97),raw=[];for(let i=0;i<w.length;i++)raw.push([1,w[i]===w[i].toUpperCase()?4:1],[0,(x[i]-x[(i+1)%x.length]+5)%5]);let z=[];for(let [t,a] of raw){if(a&&z.length&&z.at(-1)[0]===t)a=(z.pop()[1]+a)%5;if(a)z.push([t,a])}
 while(z.length>1&&z[0][0]===z.at(-1)[0]){let [t,a]=z.pop();a=(z.shift()[1]+a)%5;if(a)z.push([t,a])}
 let v=[0,0],ed=z.map(([t,d])=>{let u=v.slice();v[t]=(v[t]+d)%5;return u});
 if(z.length!==36||v[0]||v[1])throw Error('wrong abelianization');
 let counts=[0,0,0];for(let p of [2,4,6])for(let i=0;i<36;i++)for(let l=5*p;l<=36;l+=2){
    let t=z[i][0];if(ed[i][t]!==ed[(i+l)%36][t])continue;
    counts[p/2-1]++;let a=Array.from({length:l},(_,k)=>z[(i+k)%36][1]);a[l-1]=(ed[i][1-t]-ed[(i+l-1)%36][1-t]+5)%5;
    if(l===5*p&&a.every((v,k)=>v&&v===a[k%p]))throw Error('one face passed');
    if(2*(l-5*p)>=3*p&&3*p*parts(a,p)<=2*(l-5*p))throw Error('more than one face passed');
 }rows.push(counts)
 }return rows
};

// Smith
const c204smith = (n,p)=>{let r=(n-1)**2,rows=new Map();for(let i=0;i<n;i++)for(let j=0;j<n;j++){let norm=new Int32Array(n*n);for(let t=0;t<n;t++)norm[(t*i%n)*n+(t*j%n)]++;for(let u=0;u<n;u++)for(let v=0;v<n;v++){let x=new Uint8Array(r),y=new Uint8Array(r),k=0;let N=(a,b)=>norm[((a-u+2*n)%n)*n+(b-v+2*n)%n];for(let a=1;a<n;a++)for(let b=1;b<n;b++){x[k]=(N(a,b)-N(a-1,b)-N(a,b-1)+N(a-1,b-1)+2*n)%n;y[k]=(N(a,b)-N(a-i,b)+n)%n;k++}rows.set(String.fromCharCode(...x),x);rows.set(String.fromCharCode(...y),y)}}let M=Array.from(rows.values()),z=0,res=[];for(let j=n;j>1;j/=p){let piv=0;for(let a=0;a<r;a++){let i=0;while(i<M.length&&M[i][a]%p===0)i++;if(i===M.length)continue;let U=M[i];M[i]=M.at(-1);M.pop();let inv=1;while((inv*U[a])%j!==1)inv++;for(let h=0;h<r;h++)U[h]=U[h]*inv%j;for(let V of M)if(V[a]){let c=j-V[a];for(let h=0;h<r;h++)V[h]=(V[h]+c*U[h])%j}piv++}res.push(piv);z+=piv;for(let V of M)for(let h=0;h<r;h++){if(V[h]%p)throw Error('not divisible');V[h]/=p}}res.push(r-z);return [n,rows.size,res,res.reduce((s,m,k)=>s+k*m,0)+2*(res.length-1)]};

// Q
const check211 = () => {
 function coeff(i,j,u){i%=5;j%=5;let d=(j-i+5)%5;return d===0?-Number(u===i||u===(i+3)%5):d===2?Number(u===i):d===3?Number(u===j):0}
 const rows=[];
 for(let s=1;s<=4;s++){
  let row=[];for(let k=0;k<5;k++){let q=[0,0,0,0,0];for(let i=0;i<4;i++)for(let j=i+1;j<5;j++)for(let u=0;u<5;u++)q[u]+=coeff(s*i,s*j+k,u)-coeff(s*j,s*i+k,u);if(!q.every(t=>t===q[0]))throw Error();row.push(q[0]);}rows.push(row);
 }return rows;
};

// norm functional
const check223 = () => {
 const terms=[[1,2,4],[1,1,6],[1,2,5],[2,1,5]];
 const functional=Array.from({length:512},(_,i)=>terms.reduce((s,[x,y,z])=>s^Number((i&(x+8*y+64*z))===(x+8*y+64*z)),0));
 const plus=(i,j)=>((i+j)&7)+(((i&56)+(j&56))&56)+(((i&448)+(j&448))&448);
 for(let a=0;a<512;a++)for(let g=0;g<512;g++){let v=a,e=0;for(let t=0;t<8;t++){e^=functional[v];v=plus(v,g)}if(e)throw Error('translated norm not killed')}
 let v=terms.filter(([i,j,k])=>i===j&&i+k===7).length%2;if(v!==1)throw Error('no detection'); return [512*512,v]
};

// indices
const check225 = (mode) => {
  let n=8,r=512;
  const plus=(i,j)=>((i+j)&7)+(((i&56)+(j&56))&56)+(((i&448)+(j&448))&448);
  const make=(base)=>{let H=new Set([0]); for(const i of base){const old=Array.from(H);for(let t of old){let j=t; do{H.add(j); j=plus(i,j)}while(j!==t)}}return Array.from(H).sort((a,b)=>a-b)};
  const seen=new Set(), M=[];
  function append(base,w){const H=make(base); w=w||8/H.length;let key=H.join(',')+':'+w;if(seen.has(key))return;seen.add(key);let mark=new Uint8Array(r);
    for(let i=0;i<r;i++){if(mark[i])continue;let v=new Uint8Array(r);for(let h of H){let t=plus(h,i);v[t]=w;mark[t]=1}M.push(v)}}
  for(let i=1;i<r;i++)if(i&73 || mode==='full'||(mode==='top2' && i&146))append([i]);
  if(mode==='global'){append([4,32,256],2);for(let i=1;i<8;i++)append([4,32,256,(i&1)*2+(i&2)*8+(i&4)*32],1)}
  let z=0,res=[],nr=M.length;
  for(let j=n;j>1;j/=2){
    let piv=0;for(let a=0;a<r;a++){let i=0;while(i<M.length&&M[i][a]%2===0)i++;if(i===M.length)continue;
      let U=M[i];M[i]=M.at(-1);M.pop();let inv=1;while((inv*U[a])%j!==1)inv++;
      let js=[];for(let h=0;h<r;h++){U[h]=U[h]*inv%j;if(U[h])js.push(h)}for(let V of M)if(V[a]){let c=j-V[a];for(let h of js)V[h]=(V[h]+c*U[h])%j}piv++}res.push(piv);z+=piv;for(let V of M)for(let h=0;h<r;h++){if(V[h]%2)throw Error('not divisible');V[h]/=2}}
  res.push(r-z);return [mode,nr,res,res.reduce((s,m,k)=>s+k*m,0)]
};

// filtered ranks
const check228 = (p,n,b)=>{
 const r=n**b;
 function vector(i){return Array.from({length:b},(_,j)=>Math.floor(i/n**j)%n)}
 const list=Array.from({length:r},(_,i)=>vector(i));
 const dots=[];for(let u of list){let i=u.findIndex(x=>x%p);if(i<0||u[i]!==1)continue;dots.push(list.map(v=>v.reduce((sum,z,j)=>sum+z*u[j],0)%n))}
 const binom=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++){binom[i][0]=1;for(let j=1;j<=i;j++)binom[i][j]=(binom[i-1][j]+binom[i-1][j-1])%p}
 let polys=[1];for(let i=0;i<b;i++){let a=Array(polys.length+p-1).fill(0);polys.forEach((v,j)=>{for(let k=0;k<p;k++)a[j+k]+=v});polys=a}
 function H(d){if(!d)return 1;return polys.reduce((z,c,j)=>z+((j>0&&j<=d&&(d-j)%(p-1)===0)?c:0),0)}
 const pivots=Array(r);let rank=0,L=0,ranks=[];
 for(let j=0;j<Math.min(n,4*p);j++){
   for(let dot of dots){let row=Uint8Array.from(dot,x=>binom[x][j]);for(let i=0;i<r;i++){if(!row[i])continue;if(pivots[i]){let v=p-row[i];let u=pivots[i];for(let h=i;h<r;h++)row[h]=(row[h]+v*u[h])%p}
    else{let v=1;while(v*row[i]%p!==1)v++;for(let h=i;h<r;h++)row[h]=row[h]*v%p;pivots[i]=row;rank++;break}
   }}
   L+=H(j);if(j>=2*p){let d=j-2*p;L+=b*H(d+1)-H(d+2)-(d===p-1?b*(b-1)/2:0)}
   if(rank!==L)throw Error([rank,L,j]);ranks.push(rank)
 }return [p,n,b,ranks]
};

// top incidence
const check236 = (p,k)=>{
 let n=p**k,s=n-2,m=n/p;
 let sets=Array.from({length:1<<s},(_,i)=>i),wt=t=>(t.toString(2).match(/1/g)||[]).length;
 let rows=sets.filter(x=>wt(x)%(p-1)===0),cols=rows.filter(x=>wt(x)<m);
 let pivots=[],rank=0;
 for(let h of rows){let row=Uint8Array.from(cols,x=>Number(x!==h&&(x&h)===x));for(let j=0;j<row.length;j++)if(row[j]){
 if(pivots[j]){let c=p-row[j];for(let i=j;i<row.length;i++)row[i]=(row[i]+c*pivots[j][i])%p}
 else{let c=1;while(c*row[j]%p!==1)c++;for(let i=j;i<row.length;i++)row[i]=row[i]*c%p;pivots[j]=row;rank++;break}
 }}
 return [p,k,rows.length,cols.length,cols.length-rank]
};

console.log('C-203',check203());
for(const [n,p] of [[4,2],[8,2],[9,3],[16,2]])console.log('C-204',c204smith(n,p));
console.log('C-211',check211());
console.log('C-223',check223());
for(const mode of ['prim','global','full','top2'])console.log('C-225',check225(mode));
for(const a of [[2,8,2],[2,8,3],[3,9,2],[3,9,3],[5,25,2]])console.log('C-228',check228(...a));
for(const a of [[2,2],[2,3],[3,2],[5,1],[7,1],[11,1]])console.log('C-236',check236(...a));

