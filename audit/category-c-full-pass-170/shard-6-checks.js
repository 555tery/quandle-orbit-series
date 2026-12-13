// Independent finite checks, U-20261212-{475,541,542}. Run: node shard-6-checks.js
const text = x=>console.log(x);
// 475
{
for(let k=1;k<=4;k++){
let N=(1<<k)-1,U=1<<N, W=Array.from({length:1<<k},(_,u)=>{let b=0;for(let i=1;i<=N;i++)if(0x6996>>(i&u)&1)b|=1<<(i-1);return b}),K=Array.from({length:U},(_,i)=>W.filter(w=>!(w&i))),GL=[];
function build(bs,ls){if(bs.length==k)GL.push(ls.slice(1).map(z=>1<<(z-1)));else for(let t=1;t<=N;t++)if(!ls.includes(t))build([...bs,t],[...ls,...ls.map(z=>z^t)])}
build([],[0]);function p(i,P){let x=0;for(;i;i&=i-1)x|=P[31-Math.clz32(i&-i)];return x}
let v=new Uint8Array(U),T=0,M=0,cc=0,ties=0,bad=0;
for(let a=1;a<U;a++)if(!v[a]&&K[a].length==1){
T++;let s=GL.filter(P=>{let u=p(a,P);v[u]=1;return u==a});let O=new Uint8Array(U);
for(let o=a;;o=a&(o-1)){if(!O[o]){
M++;for(let P of s)O[p(o,P)]=1;
let seen=new Uint8Array(U);function val(t){let z=0;for(let w of W){let h=a&(w^t),l=K[a^h];seen[h]=1;if(l.length==1)continue;let r=0;for(let i of l){let f=0;for(let j of l){let y=i&j&o;y^=y>>>8;y^=y>>>4;if((0x6996>>(y&15))&1){f=1;break}}if(!f)r++}z+=Math.log2(l.length*r)}cc++;return z}
let base=val(0);for(let t=a;t;t=a&(t-1))if(!seen[t]){let z=val(t);if(z>base)bad++;if(z==base)ties++}
}if(!o)break}
}text({k,GL:GL.length,T,M,cc,ties,bad})}
}
// 541
{
function count(m){let z=0;for(let i=0,v=0;i<m.length;i++) if(!(v>>i&1)){z++;for(let j=i;!(v>>j&1);j=m[j])v|=1<<j}return z}
let configs=[];for(let d=0;d<4;d++)for(let r=0;r<16;r++){
let M=[];for(let k of [0,4]){let u=(r>>(k/2))&1, g=2+((r>>(1+k/2))&1),C=[u,u^1,g,g^1].map(a=>a+k);for(let a=0;a<4;a++){let i=2*C[a]+1,j=2*C[(a+1)%4];if(d>>(k/4)&1){if(i>=2*k+4)i^=1;if(j>=2*k+4)j^=1}M[i]=j;M[j]=i}}
configs.push(M)}
let n=0,neg=0,pmin=1e6,zeros=0,fneg={},miss=0;
function perm(p,m){if(m){for(let i=0;i<8;i++)if(m>>i&1)perm([...p,i],m^(1<<i));return}
n++;let P=[];for(let i=0;i<8;i++){let j=2*p[i];P[2*i+1]=j;P[j]=2*i+1}
let z=[0,0,0,0];for(let j=0;j<64;j++)z[j>>4]+=count(P.map(t=>configs[j][t]))>>1;
let d=3*z[0]-z[1]-z[2]-z[3],g=z[0]-z[3];if(d>0)pmin=Math.min(pmin,d);if(!d)zeros++;
if(g<0)fneg[g]=(fneg[g]||0)+1;
if(d<0||g<0){let s=p.map((t,i)=>t==i?-1:i).filter(i=>i>=0);let one=count(p)==9-s.length&&new Set(s.map(t=>t>>1)).size==4;if(d<0){neg++;if(d!=-16||!one||s.length!=4||!s.every(i=>i>>2!=p[i]>>2))miss++}if(g<0&&!one)miss++}}
perm([],255);text({n,neg,pmin,zeros,fneg,miss})
}
// 542
{
for(let k=2;k<=6;k++){
let F=1<<k, min=1e7,max=-1e7,n=0,q=0,neg=0,negorbits=new Set(),all=new Set(),v=Array.from({length:6*k},(_,i)=>6*(i/6|0)+(i%6+(i&1?1:5))%6),rl=[];
for(let s=0;s<F;s++){let e=[],R=[],sgn=1;for(let i=0;i<k;i++){let b=s>>i&1;sgn*=1-2*b;for(let t=0;t<2;t++){let x=i*6+4+t,y=(i+1)%k*6+2+(1^b^t);e[x]=y;e[y]=x}}
let l=0,seen=new Set();for(let i=0;i<k;i++)for(let t=0;t<2;t++) {let j=6*i+t;while(1){seen.add(j);j=v[j];seen.add(j);if(j%6<2)break;j=e[j]}R[i*2+t]=(j/6|0)*2+(j&1)}for(let i=0;i<v.length;i++) if(!seen.has(i)){let j=i;l++;while(!seen.has(j)){seen.add(j);j=v[j];seen.add(j);j=e[j]}}
for(let z=0;z<F;z++){let flip=a=>a^(z>>(a>>1)&1);rl.push([R.map((_,i)=>flip(R[flip(i)])),l,sgn])}}
function test(P){n++;let rep=P.map((a,i)=>i<a?(i>>1)*8+(a>>1):-1).sort((a,b)=>a-b).join(',');if(all.has(rep))return;all.add(rep);
let sum=0;for(let [R,l,u] of rl){let c=0;for(let i=0,bits=0;i<P.length;i++){if(bits>>i&1)continue;c++;for(let j=i;!(bits>>j&1);j=R[P[j]])bits|=(1<<j)|(1<<P[j])}sum+=u*(c+l)}
if(sum<0){neg++;negorbits.add(rep)}if(sum>0&&(!q||sum<q))q=sum;min=Math.min(sum,min);max=Math.max(sum,max)}
function solve(b,P){if(!b)return test(P);let i=31-Math.clz32(b);for(let y=b^(1<<i);y;y&=y-1){let j=31-Math.clz32(y&-y);P[i]=j;P[j]=i;solve(b^(1<<i)^(1<<j),P)}}solve(F*F-1,[]);text({k,n,orbits:all.size,min,max,q,neg})}
}
