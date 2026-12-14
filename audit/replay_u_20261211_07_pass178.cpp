// Re-audit pass 178: independent exact integer replay.
#include <bits/stdc++.h>
using namespace std; using ll=long long; const ll p=67000033,z=21284294;
ll pw(ll a,ll n){ll r=1;for(;n;n>>=1,a=a*a%p)if(n&1)r=r*a%p;return r;}
int main(){for(ll d=2;d*d<=p;d++)if(p%d==0)return 1;if(pw(z,11)!=1||z==1)return 2;
ll tab[2][5][145]; int e[5]={1,2,4,8,5};for(int t=0;t<2;t++)for(int i=0;i<5;i++){ll c=(pw(z,e[i])+pw(z,11-e[i]))%p,v=(7*t-c+p)%p;tab[t][i][0]=1;for(int j=1;j<=144;j++)tab[t][i][j]=tab[t][i][j-1]*v%p;}
ll totals[5]={},coll[5]={};for(int D=1;D<=144;D++){if(D%5!=0&&D%5!=1&&D!=2)continue;vector<ll> f;int a[5]={};for(a[1]=0;a[1]<=D;a[1]++)for(a[2]=0;a[2]<=D-a[1];a[2]++)for(a[3]=0;a[3]<=D-a[1]-a[2];a[3]++){a[4]=D-a[1]-a[2]-a[3];bool ok=true;for(int r=1;r<5&&ok;r++){if(a[r])continue;for(int i=1;i<5;i++){int v=a[(i+r)%5];if(a[i]<v)break;if(a[i]>v){ok=false;break;}}}if(!ok)continue;ll s[2]={};for(int t=0;t<2;t++)for(int r=0;r<5;r++){ll x=1;for(int i=1;i<5;i++)x=x*tab[t][(r+i)%5][a[i]]%p;s[t]=(s[t]+x)%p;}f.push_back(s[0]*p+s[1]);}
ll ex=((ll)(D+4)*(D+3)*(D+2)*(D+1)-(D>=5?(ll)(D-1)*(D-2)*(D-3)*(D-4):0))/120;if((ll)f.size()!=ex){cerr<<"count mismatch "<<D<<" "<<f.size()<<" "<<ex<<endl;return 3;}sort(f.begin(),f.end());ll n=0;for(size_t i=1;i<f.size();i++)n+=f[i]==f[i-1];totals[D%5]+=f.size();coll[D%5]+=n;}for(int i:{0,1,2})cout<<i<<" "<<totals[i]<<" "<<coll[i]<<endl;}
