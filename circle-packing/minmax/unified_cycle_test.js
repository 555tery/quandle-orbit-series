let seed=123456789;
const rand=n=>{seed=(1664525*seed+1013904223)>>>0;return seed%n};
function feasible(W){
  let a=W.map(r=>r.slice());
  for(let k=0;k<a.length;k++)for(let i=0;i<a.length;i++)for(let j=0;j<a.length;j++)
    {const x=a[i][k]+a[k][j];if(!Number.isSafeInteger(x))throw Error('unsafe integer');a[i][j]=Math.max(a[i][j],x);if(i===j&&a[i][j]>0)return false;}
  return a.every((r,i)=>r[i]<=0);
}
let cases=0,yes=0,no=0,mismatch=0,examples=[];
for(let t=0;t<20000;t++){
  let k=1+rand(10),m=2+rand(13),T=100+rand(301),a=rand(1+Math.floor(T/Math.max(1,m-2))),h=Array.from({length:k},()=>rand(1+Math.floor(T/3))),gap=Array(k).fill(0),D=Array.from({length:k},()=>Array(k).fill(0));
  for(let j=0;j<m;j++)gap[rand(k)]++;
  for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)D[i][j]=D[j][i]=rand(1+Math.floor(T/Math.max(2,k-2)));
  let v=[];
  for(let i=0;i<k;i++){v.push(i);for(let j=0;j<gap[i];j++)v.push(-1);}
  let full=v.map((x,i)=>v.map((y,j)=>i===j?0:(x<0&&y<0?a:x<0?h[y]:y<0?h[x]:D[x][y])-(j<i?T:0)));
  let reduced=D.map((r,i)=>r.map((d,j)=>{
    if(i===j)return 0;
    let c=0;for(let p=i;p!==j;p=(p+1)%k)c+=gap[p];
    return Math.max(d,c>0?h[i]+h[j]+(c-1)*a:0)-(j<i?T:0);
  }));
  let a1=feasible(full),a2=m*a<=T&&h.every(v=>2*v+(m-1)*a<=T)&&feasible(reduced);
  cases++;if(a1)yes++;else no++;
  if(a1!==a2){mismatch++;if(examples.length<3)examples.push({k,m,T,a,h,gap,D,a1,a2});}
}
console.log(JSON.stringify({cases,yes,no,mismatch,examples}));
if(mismatch)throw Error("Graph reduction disagrees with full system");
