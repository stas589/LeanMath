// Fixed-polyhex lower bound by a finite triangular-cylinder transfer graph.
// An arc joins each consecutive pair of frontier sites in the same component.
// The three bit planes record presence, the start of an arc, and its end.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>

using Key = uint64_t;
struct Edge { uint32_t empty, full; };
struct Graph {
    int w, occupied_limit, component_limit;
    Key mask;
    std::vector<Key> keys{0};
    std::vector<double> initial;
    std::vector<Edge> edges{{0,0}};
    std::vector<uint32_t> slots;
    Graph(int width,int occupied,int components,int bits)
        : w(width), occupied_limit(occupied), component_limit(components),
          mask((Key(1)<<width)-1), slots(size_t(1)<<bits) {}
    static Key mix(Key x) {
        x ^= x>>30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x>>27; x *= 0x94d049bb133111ebULL; return x^(x>>31);
    }
    uint32_t intern(Key k) {
        if (!k) return 0;
        size_t pos=mix(k)&(slots.size()-1);
        while(slots[pos]) {
            if(keys[slots[pos]]==k) return slots[pos];
            pos=(pos+1)&(slots.size()-1);
        }
        if(keys.size()>slots.size()*0.88) throw std::runtime_error("hash capacity");
        uint32_t id=keys.size(); keys.push_back(k); slots[pos]=id; return id;
    }
    // A nonempty member always has at least one surviving representative.
    Key step(Key key, bool full) const {
        Key occ=key&mask, start=(key>>w)&mask, end=(key>>(2*w))&mask;
        int label[22]={}, stack[22]={}, top=0;
        for(int i=0;i<w;i++) if(occ&(Key(1)<<i)) {
            if(end&(Key(1)<<i)) {
                if(!top) throw std::runtime_error("bad arc");
                label[i]=stack[--top];
            } else label[i]=i+1;
            if(start&(Key(1)<<i)) stack[top++]=label[i];
        }
        if(top) throw std::runtime_error("bad frontier");
        if(full) {
            int a=label[0], b=label[1], c=label[w-1];
            for(int i=0;i<w;i++) if(label[i] && (label[i]==a || label[i]==b || label[i]==c))
                label[i]=w+1;
            label[w]=w+1;
        }
        if(label[0] && std::find(label+1,label+w+1,label[0])==label+w+1) return 0;
        Key o=0,s=0,e=0;
        int prev[23]={}, groups=0;
        for(int j=1;j<=w;j++) if(int v=label[j]) {
            Key bit=Key(1)<<(j-1); o|=bit;
            if(prev[v]) {s|=Key(1)<<(prev[v]-1); e|=bit;} else ++groups;
            prev[v]=j;
        }
        if(groups>component_limit || __builtin_popcountll(o)>occupied_limit) return 0;
        // Reject crossing arcs: such a partition would not decode from these planes.
        // This is a safe pruning even without an appeal to planarity.
        top=0;
        for(int j=1;j<=w;j++) {
            Key bit=Key(1)<<(j-1);
            if(e&bit) { if(!top || stack[--top]!=label[j]) return 0; }
            if(s&bit) stack[top++]=label[j];
        }
        if(top) throw std::runtime_error("unbalanced generated arcs");
        return o|(s<<w)|(e<<(2*w));
    }
    void build() {
        intern(Key(1)<<(w-1));
        for(size_t i=1;i<keys.size();i++) {
            Key k=keys[i];
            uint32_t a=intern(step(k,false)), b=intern(step(k,true));
            edges.push_back({a,b});
        }
        fprintf(stderr,"%zu states\n",edges.size()-1);
        initial.resize(keys.size());
        for(size_t i=1;i<keys.size();i++) {
            Key occ=keys[i]&mask, ends=(keys[i]>>(2*w))&mask;
            initial[i]=std::pow(1.55,__builtin_popcountll(occ)) *
                       std::pow(0.14,__builtin_popcountll(occ^ends));
        }
        std::vector<Key>().swap(keys); std::vector<uint32_t>().swap(slots);
    }
    bool certify(int p,int q,int iterations) {
        std::vector<double> v=std::move(initial), u(v);
        v[0]=0; const double x=double(q)/p;
        for(int it=1;it<=iterations;it++) {
            double mx=0;
            for(size_t i=1;i<v.size();i++) {
                Edge a=edges[i]; u[i]=0.5*v[i]+0.5*(v[a.empty]+x*v[a.full]); mx=std::max(mx,u[i]);
            }
            if(!(mx>0)) return false;
            for(double &y:u)y/=mx;
            v.swap(u);
            if(it%50) continue;
            fprintf(stderr,"iteration %d, multiplier %.10f\n",it,mx);
            std::vector<uint64_t> z(v.size());
            for(size_t i=0;i<v.size();i++) z[i]=uint64_t(v[i]*double(Key(1)<<46));
            if(!z[1]) continue;
            uint64_t lower_million=10000000;
            for(size_t i=1;i<z.size();i++) {
                Edge e=edges[i];
                if(z[i]>z[e.empty]) {
                    using Wide=__uint128_t;
                    Wide candidate=Wide(1000000)*z[e.full]/(z[i]-z[e.empty]);
                    if(candidate<lower_million) lower_million=uint64_t(candidate);
                }
            }
            fprintf(stderr,"exact lower endpoint: %llu/1000000\n",(unsigned long long)lower_million);
            bool ok=true;
            for(size_t i=1;i<z.size();i++) {
                Edge a=edges[i];
                using Wide=__uint128_t;
                if(Wide(p)*z[a.empty]+Wide(q)*z[a.full]<Wide(p)*z[i]) {ok=false;break;}
            }
            if(ok) {printf("certified %d/%d width=%d occupancy=%d components=%d states=%zu iteration=%d\n",
                  p,q,w,occupied_limit,component_limit,edges.size()-1,it); return true;}
        }
        return false;
    }
};
int main(int argc,char **argv){
    if(argc!=8) return 2;
    int a[7]; for(int i=0;i<7;i++)a[i]=std::atoi(argv[i+1]);
    if(a[0]<3||a[0]>21||a[1]<=0||a[1]>a[0]||a[2]<=0||a[2]>a[0]||
       a[3]<4||a[3]>28||a[4]<=0||a[5]<=0||a[6]<=0) return 2;
    Graph g(a[0],a[1],a[2],a[3]);g.build();return g.certify(a[4],a[5],a[6])?0:1;
}
