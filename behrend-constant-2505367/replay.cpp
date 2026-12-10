#include <climits>
#include <iostream>
#include <fstream>
#include <vector>
#include <cmath>
#include <algorithm>
#include <cstdint>
#include <stdexcept>
using namespace std; using I=__int128_t; using U=uint64_t;
constexpr int n=32768,m=128,nt=m+1; constexpr long long Q=1LL<<22; constexpr size_t N=size_t(n+1)*nt;
I readI(istream& in){string s;in>>s;if(!in)throw runtime_error("read"); I x=0; for(char c:s)if(c!='-')x=x*10+c-'0';return s[0]=='-'?-x:x;}
struct End{uint32_t i; double r;};
struct R{I b,d,den;};
vector<R> rows(4*(n+1));
size_t ix(int i,int j){return size_t(j)*(n+1)+i;}
int main(){
 ifstream in("rows.txt");for(auto &r:rows){r.b=readI(in);r.d=readI(in);r.den=readI(in);if(r.den<=0)throw runtime_error("denominator");}
 vector<long long> F(N),P(N);ifstream f("new_witness.bin",ios::binary);f.read((char*)F.data(),F.size()*sizeof(long long));if(!f||f.peek()!=EOF)throw runtime_error("bad file size");
 for(auto v:F)if(v<=0||v>10000000000LL)throw runtime_error("bad witness");
 long long Ls=0,Lt=0;for(int j=0;j<=m;j++){P[ix(0,j)]=0;for(int i=1;i<=n;i++){P[ix(i,j)]=P[ix(i-1,j)]+F[ix(i-1,j)]+F[ix(i,j)];Ls=max(Ls,llabs(F[ix(i,j)]-F[ix(i-1,j)])*n);}if(j)for(int i=0;i<=n;i++)Lt=max(Lt,llabs(F[ix(i,j)]-F[ix(i,j-1)])*(m/2));}
 auto ceildiv=[](I x,I y){return (x+y-1)/y;}; long long err=ceildiv(I(7)*Ls+I(11)*Lt,I(8)*n*n)+ceildiv(I(14)*Ls*4,I(1000000)*8*m*m);
 auto prim=[&](long long u,int j)->I{int i=u/Q;long long r=u%Q;size_t idx=ix(i,j);I val=I(P[idx])*Q*Q;if(r){if(i>=n)throw runtime_error("out of range");val+=I(2)*F[idx]*Q*r+I(F[idx+1]-F[idx])*r*r;}return val;};
 auto exact=[&](long long a,long long b,int ti,int factor)->I{if(b<=a)return 0; int t=ti/512,w=ti%512;I p0=prim(b,t)-prim(a,t); I num=I(512-w)*p0;if(w)num+=I(w)*(prim(b,t+1)-prim(a,t+1)); // bound: max integral numerator < 2*n*1e10*Q^2*512 < 6e30; multiplication by 500000 safe
  return num*500000/(I(2)*Q*Q*512*n*factor*336557);};
 long long margin=LLONG_MAX; size_t fails=0;long long low=*min_element(F.begin(),F.end()),high=*max_element(F.begin(),F.end()); if(low<=0||high>10000000000LL)throw runtime_error("bad witness");
 for(int j=0;j<=m;j++)for(int i=0;i<=n;i++){long long u[4];for(int z=0;z<4;z++){auto r=rows[4*i+z];I v=r.b+r.d*j;if(v<0||v>I(n)*Q*r.den)throw runtime_error("endpoint");u[z]=(z%2==0)?ceildiv(v,r.den):v/r.den;} I sum=exact(u[0],u[1],56*512+i,2)+exact(u[2],u[3],128*512-2*i,4);I mg=sum-err-ceildiv(I(58050963)*F[ix(i,j)],100000000);if(mg<0)fails++;margin=min(margin,(long long)mg);}
 cout<<"nodes "<<N<<" min f "<<low<<" max f "<<high<<" Ls "<<Ls<<" Lt "<<Lt<<" allowance "<<err<<" minimum margin "<<margin<<" fails "<<fails<<endl;return fails?1:0;
}
