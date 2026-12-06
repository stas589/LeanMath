"""Reproduce the two unbounded exponent strips for the strict Erdos-Straus problem.

Run with ordinary Python 3 (no dependencies). Every accepted leaf is rechecked
directly at its own modulus. The optional pair of arguments requests a triple.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt, lcm
import sys

BOUND = 1024
PERIOD = 720
FIRST = 10

def primes_through(limit):
    table = bytearray([1]) * (limit + 1)
    table[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p*p::p] = bytes((limit-p*p)//p+1)
    return tuple(i for i, flag in enumerate(table) if flag)

PRIMES = primes_through(15000)

@lru_cache(maxsize=16384)
def square_divisors(f):
    ans = [1]
    left = f
    for p in PRIMES:
        if p*p > left:
            break
        if left % p:
            continue
        powers = [1]
        while left % p == 0:
            left //= p
            powers.extend((powers[-1]*p, powers[-1]*p*p))
        ans = [d*t for d in ans for t in powers]
    if left != 1:
        # In this program f is either 15000-smooth or is a small explicit input.
        assert left in PRIME_SET or left < 15000**2
        ans = [d*t for d in ans for t in (1, left, left*left)]
    return ans

PRIME_SET = frozenset(PRIMES)

def triple_ok(n, xyz):
    x,y,z = xyz
    return 0 < x < y < z and 4*x*y*z == n*(y*z+x*z+x*y)

def construct(n, kind, s, d):
    m = (s*n+1)//4 if kind.startswith("last") else (n+s)//4
    e, rem = divmod(m*m, d)
    assert not rem
    if kind == "inverse":
        nums = (n*m+e, n*m+n*n*d)
        other = m
    elif kind == "direct":
        nums = (n*(m+d), n*(m+e))
        other = m
    else:
        nums = (m+d, m+e)
        other = n*m
    assert all(v%s==0 for v in nums)
    xyz = tuple(sorted((other, nums[0]//s, nums[1]//s)))
    assert triple_ok(n, xyz)
    return xyz

@lru_cache(maxsize=None)
def small(n):
    if n%2==0:
        k=n//2
        xyz=(k,k+1,k*(k+1))
    elif n%4==3:
        k=(n+1)//4
        xyz=(k,n*k+1,n*k*(n*k+1))
    else:
        for q in PRIMES:
            if q*q>n: break
            if n%q==0:
                xyz=tuple(v*(n//q) for v in small(q))
                assert triple_ok(n,xyz)
                return xyz
        for s in range(3,n,4):
            m=(n+s)//4
            for d in square_divisors(m):
                if (1+4*d)%s==0:
                    return construct(n,"inverse",s,d)
                if (m+d)%s==0 and gcd(s,d)==1:
                    return construct(n,"direct",s,d)
            m=(s*n+1)//4
            # This faster branch suffices for the small concrete inputs here.
            for d in range(1,100):
                if m*m%d==0 and (m+d)%s==0 and gcd(s,d)==1:
                    return construct(n,"last",s,d)
        raise ValueError(n)
    assert triple_ok(n,xyz)
    return xyz

@lru_cache(maxsize=None)
def pool(base, step):
    primes = tuple(q for q in PRIMES if q>=5 and pow(base,step,q)==1)
    product=1
    for q in primes:
        power=q
        while pow(base,step,power*q)==1:
            power*=q
        product*=power
    return product,primes

def exponents(base, fixed, i):
    if base==6:
        return (i+max(fixed,0),i+max(-fixed,0))
    return (i,fixed) if base==2 else (fixed,i)

def residue(base,fixed,i,mod):
    a,b=exponents(base,fixed,i)
    return (1+pow(2,a,mod)*pow(3,b,mod))%mod

def candidate(base,fixed,i,step,limit):
    if base==3 and fixed==3 and i%3==step%3==0:
        return ("cube",)
    if base==6 and fixed==3 and i%3==step%3==0:
        return ("diagonalCube",)
    if base==6 and fixed==-1 and i%40==step%40==0:
        return ("quartic",)
    a,b=exponents(base,fixed,i)
    product,primes=pool(base,step)
    T=product*2**min(a,12)*3**min(b,8)
    n=residue(base,fixed,i,T)
    for q in primes:
        if n%q==0:
            return ("scale",q)
    for s in range(3,limit+1,4):
        for last in (False,True):
            m=(s*n+1)//4 if last else (n+s)//4
            f=gcd(m,T//4)
            for d in square_divisors(f):
                if (1+4*d)%s==0:
                    return ("lastInverse" if last else "inverse",s,d,f)
                if T%(4*s)==0 and gcd(s,d)==1 and (m+d)%s==0:
                    return ("lastDirect" if last else "direct",s,d,f)
    return None

def check_leaf(base,fixed,i,step,cert):
    kind=cert[0]
    if kind=="cube":
        assert base==3 and fixed==3 and i%3==step%3==0
        return
    if kind=="diagonalCube":
        assert base==6 and fixed==3 and i>=6 and i%3==step%3==0
        return
    if kind=="quartic":
        assert base==6 and fixed==-1 and i>=4 and i%40==step%40==0
        assert pow(6,10,11)==1
        return
    if kind=="scale":
        q=cert[1]
        assert residue(base,fixed,i,q)==residue(base,fixed,i+step,q)==0
        assert triple_ok(q,small(q))
        return
    _,s,d,f=cert
    direct=kind in ("direct","lastDirect")
    a,b=exponents(base,fixed,i)
    assert s>=3 and s%4==3 and 1+(2**a)*(3**b)>s
    assert f>0 and d>0 and f*f%d==0
    M=4*(lcm(f,s) if direct else f)
    n=residue(base,fixed,i,M)
    assert residue(base,fixed,i+step,M)==n
    numerator=s*n+1 if kind.startswith("last") else n+s
    assert numerator%(4*f)==0
    if direct:
        assert (numerator//4+d)%s==0 and gcd(s,d)==1
    else:
        assert (1+4*d)%s==0

def tree(base,fixed,i,step,depth):
    cert=candidate(base,fixed,i,step,3000)
    if cert:
        check_leaf(base,fixed,i,step,cert)
        return cert
    if depth:
        for k in (2,3,5,7,11,13,17,19,23,29,31):
            children=[]
            for j in range(k):
                child=tree(base,fixed,i+j*step,step*k,depth-1)
                if child is None:
                    break
                children.append(child)
            if len(children)==k:
                return ("split",children)
    return None

def verified_tree(base,fixed,i):
    for depth in (0,1,2):
        t=tree(base,fixed,i,PERIOD,depth)
        if t is not None:
            return t
    raise AssertionError((base,fixed,i))

def count(t,stats):
    if t[0]=="split":
        for child in t[1]:
            count(child,stats)
    else:
        stats[t[0]]+=1

def solution(a,b):
    if min(a,b)<0 or min(a,b,abs(a-b))>BOUND or a==b==0:
        raise ValueError("outside the stated domain")
    n=1+2**a*3**b
    if a<2:
        return small(n)
    if a==2:
        return construct(n,"inverse",3,2)
    if b==0:
        if a%2:
            return tuple(v*(n//3) for v in small(3))
        return ((n+1)//3,n,n*((n+1)//3))
    if b==1:
        from generalized_proth import solve
        return solve(0,a)
    if max(a,b)<FIRST:
        return small(n)
    base,fixed,m=(2,b,a) if a>=FIRST and b<=BOUND else (3,a,b)
    if min(a,b)>BOUND:
        base,fixed,m=6,a-b,min(a,b)
    i=FIRST+(m-FIRST)%PERIOD
    step=PERIOD
    t=verified_tree(base,fixed,i)
    while t[0]=="split":
        k=len(t[1])
        j=((m-i)//step)%k
        t=t[1][j]
        i+=j*step
        step*=k
    if t[0]=="cube":
        u=2*3**(b//3)
        return tuple(v*(u*u-u+1) for v in small(u+1))
    if t[0]=="diagonalCube":
        u=2*6**(m//3)
        return tuple(v*(u*u-u+1) for v in construct(u+1,"inverse",7,5))
    if t[0]=="quartic":
        u=6**(m//4)
        return construct(n,"inverse",11,(u*u+2*u+2)//2)
    if t[0]=="scale":
        return tuple(v*(n//t[1]) for v in small(t[1]))
    return construct(n,*t[:3])

def verify():
    stats=Counter()
    for a in range(FIRST):
        for b in range(FIRST):
            if a+b:
                assert triple_ok(1+2**a*3**b,solution(a,b))
    roots=0
    for base in (2,3,6):
        for fixed in range({2:2,3:3,6:-BOUND}[base],BOUND+1):
            for i in range(FIRST,FIRST+PERIOD):
                count(verified_tree(base,fixed,i),stats)
                roots+=1
    print("roots",roots,"leaves",sum(stats.values()),dict(sorted(stats.items())))
    for a,b in ((3,1440),(288,433),(180,721),(2049,433),(1024,3030),
                (4096,2),(4,3000),(2,512),(199,0),(2160,1),(1440,1441),(1443,1440),(2013,2059)):
        assert triple_ok(1+2**a*3**b,solution(a,b))
    print("99 small inputs and 13 sample triples verified")

if __name__=="__main__":
    if len(sys.argv)==3:
        a,b=map(int,sys.argv[1:])
        xyz=solution(a,b)
        assert triple_ok(1+2**a*3**b,xyz)
        print(*xyz)
    else:
        verify()
