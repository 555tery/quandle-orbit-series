// Standalone Node.js. 555tery/quandle-orbit-series #80 log 57, #100 comment 7478297543.
// Check every coefficient of the eight-coset identity in C8 x C8 x C4.
const signedCosets=[[-1,[1,0,0],[[2,0,0],[0,4,0],[1,2,2]]],[1,[3,0,0],[[4,0,0],[1,1,0]]],[1,[0,0,2],[[4,0,0],[2,1,0]]],[1,[0,0,0],[[4,0,0],[0,4,0],[3,1,1]]],[-1,[1,2,0],[[4,0,0],[0,4,0],[0,3,1]]],[-1,[0,1,0],[[4,0,0],[0,4,0],[3,0,1]]],[-1,[0,1,0],[[4,0,0],[2,2,0],[0,0,2]]],[1,[1,1,0],[[4,0,0],[0,4,0],[0,0,1]]]];
const plus=(a,b)=>a.map((v,k)=>(v+b[k])%[8,8,4][k]);
const residual=new Int16Array(256);
function addCoset(sign, v, gens) {
  const seen=new Set([String(v)]), points=[v];
  for (const x of points) for (const y of gens) {
    const z=plus(x,y);
    if(!seen.has(String(z))){points.push(z); seen.add(String(z));}
  }
  for(const [a,b,c] of points) residual[(a*8+b)*4+c]+=sign;
  return points.length;
}
for(const tuple of signedCosets)if(addCoset(...tuple)!==16)throw Error('wrong subgroup order');
for(let i=0;i<2;i++) for(let j=0;j<2;j++)
  addCoset(-((-1)**(i+j)),[i,j,0],[[4,0,0],[0,4,0],[0,0,2]]);
if(residual.some(x=>x!==0))throw Error('nonzero coefficient');
console.log('C-250: all 256 coefficients OK; no inference of rank 28 from this test.');
// Original orbit enumerator from #100; checks all counts before comparing totals.

function check(degrees) {
  function prime(n) {
    for (let d = 2; d * d <= n; d++) if (n % d === 0) return false;
    return true;
  }
  let p = 67000001;
  while (p % 11 !== 1 || !prime(p)) p++;
  function power(base, exponent) {
    let value = 1;
    for (; exponent > 0; exponent = Math.floor(exponent / 2)) {
      if (exponent % 2) value = value * base % p;
      base = base * base % p;
    }
    return value;
  }
  let base = 2;
  while (power(base, (p - 1) / 11) === 1) base++;
  const z = power(base, (p - 1) / 11);
  const roots = [1,2,4,8,5].map(k => (power(z,k) + power(z,11-k)) % p);
  const powers = [0, 7].map(t => roots.map(c =>
    Array.from({length:142}, (_, e) => power((t - c + p) % p, e))));
  const a = [0,0,0,0,0];
  function canonical() {
    for (let r = 1; r < 5; r++) {
      if (a[r] !== 0) continue;
      for (let i = 1; i < 5; i++) {
        const rotated = a[(i + r) % 5];
        if (a[i] < rotated) break;
        if (a[i] > rotated) return false;
      }
    }
    return true;
  }
  function trace(table) {
    let sum = 0;
    for (let r = 0; r < 5; r++) {
      let product = 1;
      for (let i = 1; i < 5; i++)
        product = product * table[(i+r)%5][a[i]] % p;
      sum += product;
    }
    return sum % p;
  }
  let total = 0, collisions = 0;
  const rows = [];
  for (const D of degrees) {
    const capacity = (D + 3) * (D + 2) * (D + 1) / 6;
    const fingerprints = new Float64Array(capacity);
    let used = 0;
    for (a[1] = 0; a[1] <= D; a[1]++)
      for (a[2] = 0; a[2] <= D-a[1]; a[2]++)
        for (a[3] = 0; a[3] <= D-a[1]-a[2]; a[3]++) {
          a[4] = D-a[1]-a[2]-a[3];
          if (canonical()) fingerprints[used++] = trace(powers[0]) * p + trace(powers[1]);
        }
    const sorted = fingerprints.subarray(0,used).sort();
    let duplicates = 0;
    for (let i = 1; i < used; i++) if (sorted[i-1] === sorted[i]) duplicates++;
    const expected = ((D+4)*(D+3)*(D+2)*(D+1) - (D-1)*(D-2)*(D-3)*(D-4))/120;
    if (used !== expected) throw new Error("Orbit count mismatch at degree " + D);
    rows.push([D,used,duplicates]);
    total += used;
    collisions += duplicates;
  }
  return {p, z, roots, rows, total, collisions};
  
}

for(const [degrees,expected,expectedCollisions] of [[Array.from({length:29},(_,i)=>1+5*i),3533244,0],[Array.from({length:28},(_,i)=>5+5*i),3435775,0],[[2],3,1]]) {
  const {p,z,total,collisions}=check(degrees);
  if(p!==67000033 || z!==21284294 || expected!==total || expectedCollisions!==collisions)throw Error('unexpected orbit count or collision');
  console.log({first:degrees[0],last:degrees[degrees.length-1],total,collisions});
}

