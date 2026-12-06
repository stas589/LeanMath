"""Verify the reduction to three exponent classes; run beside pierpont_strips.py."""
from collections import Counter
from functools import lru_cache
from math import gcd,lcm
from pierpont_strips import PRIMES, small, square_divisors, triple_ok

EXCEPTIONS={(1008,433),(3528,433),(4788,433)}
stats=Counter()
gaps=set()

def residue(a,b,modulus):
    return (1 + pow(2,a,modulus)*pow(3,b,modulus)) % modulus

def first_large(r,step):
    return r + step*max(0,(1025-r+step-1)//step)

@lru_cache(maxsize=None)
def pool(step):
    primes=tuple(q for q in PRIMES if q>=5 and pow(2,step,q)==pow(3,step,q)==1)
    product=2**12*3**8
    for q in primes:
        power=q
        while pow(2,step,power*q)==pow(3,step,power*q)==1:
            power*=q
        product*=power
    return product,primes

@lru_cache(maxsize=None)
def quartic(c,u):
    s=4*c-1
    half=pow(2,-1,s)
    A=(u*u+2*u+2)*half % s
    B=(u*u-2*u+2)*half % s
    m=c*A*B % s
    for d0 in square_divisors(c):
        for i in range(3):
            for j in range(3):
                d=d0*A**i*B**j
                if (1+4*d)%s==0 or (m+d)%s==0 and gcd(s,d)==1:
                    return True
    return False

@lru_cache(maxsize=None)
def quartic_orbit(c,u,g,h):
    s=4*c-1
    seen={u}
    todo=[u]
    while todo:
        t=todo.pop()
        if not quartic(c,t):
            return False
        for delta in (g,h):
            v=t*delta % s
            if v not in seen:
                todo.append(v)
                seen.add(v)
    return True

def choose(a,b,P):
    common=gcd(gcd(a,b),P)
    odd=common//(common & -common)
    if odd>1:
        return ("descent",odd)
    assert P%4==0
    c=2**(a%4)*3**(b%4)
    s=4*c-1
    if gcd(6,s)==1:
        u=pow(2,a//4,s)*pow(3,b//4,s)%s
        if quartic_orbit(c,u,pow(2,P//4,s),pow(3,P//4,s)):
            return ("quartic",c)
    T,qs=pool(P)
    n=residue(first_large(a,P),first_large(b,P),T)
    for q in qs:
        if n%q==0:
            return ("scale",q)
    for s in range(3,2501,4):
        for last in (False,True):
            m=(s*n+1)//4 if last else (n+s)//4
            f=gcd(m,T//4)
            for d in square_divisors(f):
                if (1+4*d)%s==0:
                    return ("last" if last else "inverse",s,d,f)
                if not last and T%(4*s)==0 and gcd(s,d)==1:
                    if (m+d)%s==0:
                        return ("direct",s,d,f)
                    if (n*n+4*d)%s==0:
                        return ("complement",s,d,f)
    return None

def check(a,b,P,cert):
    kind=cert[0]
    A=first_large(a,P)
    B=first_large(b,P)
    if kind=="descent":
        r=cert[1]
        assert r>1 and r%2==1 and A%r==B%r==P%r==0
        return
    if kind=="quartic":
        c=cert[1]
        assert P%4==0 and c==2**(A%4)*3**(B%4)
        s=4*c-1
        u=pow(2,A//4,s)*pow(3,B//4,s)%s
        assert gcd(6,s)==1 and quartic_orbit(c,u,pow(2,P//4,s),pow(3,P//4,s))
        return
    if kind=="scale":
        q=cert[1]
        assert residue(A,B,q)==residue(A+P,B,q)==residue(A,B+P,q)==0
        assert triple_ok(q,small(q))
        return
    _,s,d,f=cert
    assert 2<s<=2500 and s%4==3 and f>0 and d>0 and f*f%d==0
    extra=kind in ("direct","complement")
    mod=4*(lcm(f,s) if extra else f)
    n=residue(A,B,mod)
    assert residue(A+P,B,mod)==residue(A,B+P,mod)==n
    num=s*n+1 if kind=="last" else n+s
    assert num%(4*f)==0
    if kind=="direct":
        assert (num//4+d)%s==0 and gcd(s,d)==1
    elif kind=="complement":
        assert (n*n+4*d)%s==0 and gcd(s,d)==1
    else:
        assert kind in ("last","inverse") and (1+4*d)%s==0

def visit(a,b,P):
    cert=choose(a,b,P)
    if cert is not None:
        check(a,b,P,cert)
        stats[cert[0]]+=1
        return
    if P==5040 and (a,b) in EXCEPTIONS:
        gaps.add((a,b))
        return
    if P==120:
        k=6
    elif P==720:
        k=3 if (a,b) in ((185,2),(545,2)) else 7
    elif P==5040:
        k=3
    else:
        raise AssertionError(("uncovered",a,b,P))
    stats["split"]+=1
    for i in range(k):
        for j in range(k):
            visit(a+P*i,b+P*j,P*k)

if __name__=="__main__":
    for a in range(120):
        for b in range(120):
            visit(a,b,120)
    assert gaps==EXCEPTIONS
    print(dict(sorted(stats.items())))
    print("uncertified cells modulo 5040:",sorted(gaps))
