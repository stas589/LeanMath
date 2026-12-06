"""Enumerate type II roots with the minimal precision supplied by transposition."""
from functools import lru_cache
from math import gcd, isqrt

from prime_power_rows import typed_roots


@lru_cache(maxsize=1)
def trial_primes(limit):
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = bytes(2)
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p+1)
    return [p for p in range(2,limit+1) if sieve[p]]


def divisors(n, primes):
    ds = [1]
    for p in primes:
        if p*p>n:
            break
        if n%p:
            continue
        base = ds[:]
        power = 1
        while n%p==0:
            n //= p
            power *= p
            ds.extend(a*power for a in base)
    if n>1:
        ds += [a*n for a in ds]
    return ds


def type_ii_rows(N, ell):
    # B <= C, and D*B*C <= N/2 by the equation.
    bound = N//2
    primes = trial_primes(isqrt(3*N)+1)
    for B in range(1,isqrt(bound)+1):
        if B%ell==0:
            continue
        for D in range(1,min(bound//(B*B),isqrt(bound//B))+1):
            if D%ell==0:
                continue
            v=4*D*B
            for z in divisors(N+v*B,primes):
                if (z+1)%v:
                    continue
                A=(z+1)//v
                h=(N+v*B)//z
                C,rem=divmod(N+h,v)
                if not rem and C>=max(B,D) and gcd(B,C)==1 and (C*A)%ell:
                    yield D,A,B,C
        for C in range(B,isqrt(bound//B)+1):
            if C%ell==0 or gcd(B,C)>1:
                continue
            for A in divisors(B+C,primes):
                if A%ell==0:
                    continue
                D,rem=divmod(N+(B+C)//A,4*B*C)
                if not rem and D>C and D%ell:
                    yield D,A,B,C


def compressed(ell,k):
    assert k>0 and k%2
    N=ell**k
    T=ell**((k+1)//2)
    best={}
    for D,A,B,C in type_ii_rows(N,ell):
        assert 4*D*A*B*C==N*A+B+C
        for m,n in ((B,C),(C,B)):
            f=4*A*D*m-1
            r=-f%T
            assert r*n%T==(-m)%T
            if r%ell in (1,ell-1):
                continue
            if r not in best or (4*A*D,f)<best[r][:2]:
                best[r]=(4*A*D,f,D,A,m,n)
    return best


def check_progression(ell,k,r,row):
    from math import lcm
    v,f,D,A,m,n = row
    S = ell**((k-1)//2)
    T = ell*S
    h = v*n-1
    a,d = S*A,ell*D
    assert f*h == 4*a*a*d+1 and f==v*m-1
    assert (r*n+m)%T==0 and (r+f)%T==0
    away = lcm(24,v)
    period = away*T
    residue = 1+away*((r-1)*pow(away,-1,T)%T)
    p = residue+period*(f//period+1)
    c,rem = divmod(p+f,4*a*d)
    b = c*h-a
    x,y,z = d*c*a,d*c*b,p*d*a*b
    assert rem==0 and 0<x<y<z and 4*x*y*z==p*(x*y+y*z+x*z)
    return residue,period


def check_seventeen():
    ell=17
    base=set.union(*typed_roots(ell,ell))
    prior=set()
    for k,expected in [(3,8),(5,30),(7,68)]:
        here=compressed(ell,k)
        new={r:row for r,row in here.items() if r%ell not in base and
             all(r%mod!=s for mod,s in prior)}
        assert len(new)==expected
        progressions=[check_progression(ell,k,r,row) for r,row in new.items()]
        print('exponent',k,'additional residues',len(new),'smallest period',
              min(progressions,key=lambda pair:pair[1]))
        if k==3:
            raw=typed_roots(ell**3,ell)
            assert set(here)=={r%(ell**2) for r in raw[1] if r%ell not in (1,ell-1)}
            prior.update((ell**3,r) for r in raw[0])
        prior.update((ell**((k+1)//2),r) for r in here)


def check_cube_exception():
    ell=37
    nonsquares={r for r in range(1,ell) if pow(r,(ell-1)//2,ell)==ell-1}
    at_cube=typed_roots(ell**3,ell)
    assert {r%ell for r in at_cube[0]}==nonsquares
    assert nonsquares-{r%ell for r in at_cube[1]}=={5,15}
    for k in (3,5):
        witnessed=set()
        for D,A,B,C in type_ii_rows(ell**k,ell):
            assert 4*D*A*B*C==ell**k*A+B+C
            witnessed.update((-B*pow(C,-1,ell)%ell,-C*pow(B,-1,ell)%ell))
        assert nonsquares-witnessed==({5,15} if k==3 else set())
    print('37: type II misses 5 and 15 at the cube; the fifth power attains all nonsquares')


if __name__=='__main__':
    check_seventeen()
    check_cube_exception()
