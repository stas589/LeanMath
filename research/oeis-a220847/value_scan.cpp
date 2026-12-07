// Exhaustive inverse check for A220847 up to a common numerator 10^e.
// Build with c++ -O3 -std=c++17 value_scan.cpp -o value_scan.
// No probabilistic primality tests. Requires unsigned __int128.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
using Factors = std::vector<std::pair<U,unsigned>>;

std::string decimal(Wide x) {
    std::string s;
    do { s += char('0' + x%10); x /= 10; } while (x);
    std::reverse(s.begin(),s.end());
    return s;
}
bool power_le(U base, unsigned exponent, Wide bound) {
    Wide r=1;
    for (unsigned i=0;i<exponent;++i) {
        if (base && r>bound/base) return false;
        r*=base;
    }
    return r<=bound;
}
U iroot(Wide n,unsigned e) {
    U x=U(std::pow(static_cast<long double>(n),1.0L/e));
    while (!power_le(x,e,n)) --x;
    while (power_le(x+1,e,n)) ++x;
    return x;
}
struct Prime {
    U p, inverse, threshold;
    explicit Prime(U n):p(n),inverse(n),threshold(UINT64_MAX/n) {
        // Newton iteration for the inverse of an odd number modulo 2^64.
        for(int i=0;i<6;++i) inverse*=2-n*inverse;
    }
    bool divides(U n) const {
        return p==2 ? (n%2==0) : n*inverse<=threshold;
    }
};

struct Search {
    Wide limit;
    std::vector<Prime> primes;
    std::vector<std::pair<Wide,U>> high;
    U counts[4]={}, collisions=0, tests=0;
    explicit Search(Wide cap):limit(cap) {
        U top=std::max<U>({iroot(limit,3)/4+1,iroot(limit,4)+1,100});
        std::vector<bool> sieve(top+1,true);
        for(U p=2;p<=top;++p) if(sieve[p]) {
            primes.emplace_back(p);
            if(p<=top/p) for(U k=p*p;k<=top;k+=p) sieve[k]=false;
        }
    }
    bool is_prime(U n) const {
        if(n<2) return false;
        for(auto &d:primes) {
            if(d.p>n/d.p) return true;
            if(d.divides(n)) return false;
        }
        // Only used on witnesses (and in independent validation).
        for(U d=primes.back().p+1;d<=n/d;++d) if(n%d==0) return false;
        return true;
    }
    void hit(U a,U b,Wide value) {
        if(a==b) return;
        ++collisions;
        std::cout<<"collision "<<a<<" "<<b<<" "<<decimal(value)<<"\n";
    }
    void check_semiprime(U n,Wide F,U p) {
        ++tests;
        Wide D=1+4*(p+1)*(F/p);
        U s=U(std::sqrt(static_cast<long double>(D)));
        while(Wide(s)*s>D) --s;
        while(Wide(s+1)*(s+1)<=D) ++s;
        if(Wide(s)*s!=D || (s-1)%(2*(p+1))) return;
        U r=(s-1)/(2*(p+1));
        if(r<=p || !is_prime(r)) return;
        U m=p*r;
        assert(Wide(m)*(m+r+1)==F);
        hit(n,m,F+1);
    }
    void low_partners(U n,Wide A,const Factors &fs) {
        Wide F=A-1;
        // For a square (resp. cube) of a prime, F lies between successive
        // third (resp. sixth) powers of the base and of its successor.
        U p=iroot(F,3);
        if(Wide(p)*p*(p+1)==F && is_prime(p)) hit(n,p*p,A);
        p=iroot(F,6);
        U m=p*p*p;
        if(Wide(m)*(m+p*p+1)==F && is_prime(p)) hit(n,m,A);
        // For m=p*r, p<r prime, F=p*r*((p+1)*r+1). In particular
        // p^4 < F and p divides either n or F/n.
        U bound=iroot(F,4);
        for(auto pe:fs) if(pe.first<=bound) check_semiprime(n,F,pe.first);
        Wide b=F/n;
        assert(b*n==F);
        std::size_t j=0;
        for(;b>UINT64_MAX && j<primes.size() && primes[j].p<=bound;++j) {
            U d=primes[j].p;
            if(b%d==0) {
                if(n%d) check_semiprime(n,F,d);
                do { b/=d; } while(b%d==0);
            }
        }
        if(b>UINT64_MAX) return; // All primes up to bound were tested.
        U small=U(b);
        for(;j<primes.size();++j) {
            const Prime &d=primes[j];
            if(d.p>bound || d.p*d.p>small) break;
            if(!d.divides(small)) continue;
            if(n%d.p) check_semiprime(n,F,d.p);
            do {small/=d.p;} while(d.divides(small));
        }
        // All smaller prime divisors were removed. If an untested
        // residual is <=bound, it is prime.
        if(small>=2 && small<=bound && n%small) check_semiprime(n,F,small);
    }
    void visit(U n,const Factors &fs,unsigned family) {
        std::vector<U> ds{1};
        for(auto [p,e]:fs) {
            auto k=ds.size();
            U power=1;
            for(unsigned i=1;i<=e;++i) {
                power*=p;
                for(std::size_t j=0;j<k;++j) ds.push_back(ds[j]*power);
            }
        }
        std::sort(ds.begin(),ds.end());
        assert(ds.back()==n);
        Wide A=0;
        for(U d:ds) {
            A=A*d+1;
            if(A>limit) return;
        }
        ++counts[family];
        high.emplace_back(A,n);
        low_partners(n,A,fs);
    }
    void run() {
        // With k divisors, D=product of divisors satisfies D^2=n^k,
        // and A>=D. Thus k>=8 implies n<=limit^(1/4).
        U last=iroot(limit,4);
        for(U n=2;n<=last;++n) {
            U x=n, tau=1;
            Factors factors;
            for(auto &d:primes) {
                if(d.p*d.p>x) break;
                if(!d.divides(x)) continue;
                unsigned e=0;
                do {x/=d.p;++e;} while(d.divides(x));
                factors.emplace_back(d.p,e);tau*=e+1;
            }
            if(x>1) {factors.emplace_back(x,1);tau*=2;}
            if(tau>=8) visit(n,factors,3);
        }
        // The divisor counts 5,6,7 are exhausted by prime powers with
        // exponents 4,5,6 and by p^2*q with distinct primes.
        for(unsigned e=4;e<=6;++e) {
            U maxp=iroot(limit,e*(e+1)/2);
            for(auto &d:primes) {
                if(d.p>maxp) break;
                U n=1;
                for(unsigned j=0;j<e;++j) n*=d.p;
                visit(n,{{d.p,e}},e-4);
            }
        }
        U six_limit=iroot(limit,3);
        for(auto &d:primes) {
            U p=d.p;
            if(2*p*p>six_limit) break;
            for(auto &f:primes) {
                U q=f.p;
                if(q>six_limit/(p*p)) break;
                if(q!=p) visit(p*p*q,{{p,2},{q,1}},1);
            }
        }
        std::sort(high.begin(),high.end());
        for(std::size_t i=1;i<high.size();++i)
            if(high[i].first==high[i-1].first)
                hit(high[i].second,high[i-1].second,high[i].first);
    }
};
int main(int argc,char **argv) {
    if(argc!=2) return 2;
    int e=std::stoi(argv[1]);
    if(e<4 || e>24) return 2;
    Wide cap=1;for(int i=0;i<e;++i) cap*=10;
    Search search(cap);search.run();
    std::cout<<"value cap "<<decimal(cap)<<"\ninputs with 5, 6, 7, >=8 divisors:";
    for(U c:search.counts) std::cout<<" "<<c;
    std::cout<<"\nsemiprime discriminants "<<search.tests<<"\ncollisions "<<search.collisions<<"\n";
    return search.collisions ? 1:0;
}
