#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
using Order = std::array<int,8>;
const Order identity{0,1,2,3,4,5,6,7};
using Counts = std::array<int,40320>;

// Enumerate the women's linear extensions. In lexicographic numbering every
// first-choice block has size (number of remaining labels minus one)!.
void extensions(int left, const Order& before, int index, int weight, Counts& counts) {
    constexpr int factorial[]{1,1,2,6,24,120,720,5040};
    if (!left) { counts[index] += weight; return; }
    int stride=factorial[__builtin_popcount(unsigned(left))-1];
    for (int bits=left; bits; bits &= bits-1) {
        int i=__builtin_ctz(unsigned(bits));
        if (!(before[i]&left))
            extensions(left^(1<<i),before,index,weight,counts);
        index+=stride;
    }
}

int main() {
    std::set<Order> seen;
    std::map<int,long long> histogram;
    std::map<int,int> maxByMale;
    long long complementaryAt268=0;
    int types=0;
    Order male=identity;
    do {
        if (seen.count(male)) continue;
        ++types;
        for(int a=1;a<8;++a) for(int b=1;b<8;++b) if(b!=a)
        for(int c=1;c<8;++c) if(c!=a && c!=b && c!=(a^b))
        for(int t=0;t<8;++t) {
            Order image{};
            for(int j=0;j<8;++j) {
                int x=male[j];
                image[j]=t ^ ((x&1)?a:0) ^ ((x&2)?b:0) ^ ((x&4)?c:0);
            }
            seen.insert(image);
        }
        Counts counts{};
        Order matching=identity;
        do {
            Order before{};
            for(int m=0;m<8;++m) {
                for(int diff:male) {
                    int w=m^diff;
                    if(w==matching[m]) break;
                    int partner=int(std::find(matching.begin(),matching.end(),w)-matching.begin());
                    before[diff] |= 1<<(partner^w);
                }
            }
            extensions(255,before,0,1,counts);
        } while(std::next_permutation(matching.begin(),matching.end()));
        int best=*std::max_element(counts.begin(),counts.end());
        ++maxByMale[best];
        if(best==268) { for(int x:male) std::cout<<x; std::cout<<" maximum 268\n"; }
        Order female=identity;
        int idx=0;
        do {
            int value=counts[idx++];
            histogram[value]+=1344;
            if(value==268 && std::equal(male.begin(),male.end(),female.rbegin()))
                complementaryAt268+=1344;
        } while(std::next_permutation(female.begin(),female.end()));
    } while(std::next_permutation(male.begin(),male.end()));
    std::cout<<"male types "<<types<<" orders covered "<<seen.size()<<"\n";
    long long total=0;
    for(auto [v,n]:histogram) total+=n;
    std::cout<<"total profiles "<<total<<" complementary attaining 268 "<<complementaryAt268<<"\n";
    int i=0;
    for(auto it=histogram.rbegin();it!=histogram.rend() && i<10;++it,++i)
        std::cout<<it->first<<" "<<it->second<<"\n";
    for(auto [v,n]:maxByMale) std::cout<<"male-class best "<<v<<" classes "<<n<<"\n";
}
