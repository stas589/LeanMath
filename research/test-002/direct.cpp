#include <algorithm>
#include <array>
#include <iostream>
#include <string>
using Mask = unsigned;
using Domains = std::array<Mask,16>;
Mask compatible[16][16][16];
long long count(Domains dom,Mask rows) {
    if(!rows) return 1;
    int m=-1, size=17;
    for(Mask r=rows;r;r&=r-1) {
        int j=__builtin_ctz(r), s=__builtin_popcount(dom[j]);
        if(s<size) {size=s; m=j;}
    }
    long long total=0;
    rows ^= 1u<<m;
    for(Mask opts=dom[m];opts;opts&=opts-1) {
        int w=__builtin_ctz(opts);
        Domains child=dom;
        bool ok=true;
        for(Mask r=rows;r && ok;r&=r-1) {
            int j=__builtin_ctz(r);
            child[j]&=compatible[m][w][j];
            ok=child[j]!=0;
        }
        if(ok) total+=count(child,rows);
    }
    return total;
}
int main(int argc,char** argv) {
    if(argc!=3) return 2;
    std::string male=argv[1],female=argv[2], alphabet="0123456789abcdef";
    int n=int(male.size());
    if(n!=8 && n!=16) return 2;
    for(auto order:{male,female}) {
        std::sort(order.begin(),order.end());
        if(order!=alphabet.substr(0,n)) return 2;
    }
    for(int m=0;m<n;++m) for(int w=0;w<n;++w)
    for(int j=0;j<n;++j) for(int v=0;v<n;++v) {
        auto ranks=[&](const std::string& o,int x){return o.find(alphabet[x]);};
        bool block1=ranks(male,m^v)<ranks(male,m^w) && ranks(female,m^v)<ranks(female,j^v);
        bool block2=ranks(male,j^w)<ranks(male,j^v) && ranks(female,j^w)<ranks(female,m^w);
        if(w!=v && !block1 && !block2) compatible[m][w][j]|=1u<<v;
    }
    Domains domains;
    domains.fill((1u<<n)-1);
    std::cout<<male<<" "<<female<<" "<<count(domains,(1u<<n)-1)<<"\n";
}
