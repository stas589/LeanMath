"""Enumerate the two normalized coordinates for a fixed prime-power shift factor."""
from functools import lru_cache
from math import gcd
from local_index import divisors


@lru_cache(maxsize=16384)
def parts(n):
    return divisors(n)


def shift_rows(t):
    # Sort the two coordinate factors A <= C. Orientation is restored below.
    for a in range(1, (t+1)//2+1):
        for n in range(t//(4*a)+1, 2*t*a//(4*a*a-1)+1):
            delta=4*n*a-t
            for k in parts(n):
                c,rem=divmod(t*a+k,delta)
                if rem or c<a or (a+c)%k or gcd(a,c)!=1 or gcd(a*c,t)!=1:
                    continue
                q=t*((a+c)//k)
                for u,v in ((a,c),(c,a)) if a!=c else ((a,c),):
                    residue=-v*pow(u,-1,t)%t
                    yield residue,u,v,q


def bounded_complements(r):
    """List (t,A,B,C,m,u) with A(4mBC-t)=B+C and tu=rB+C."""
    for c in range(1,(r+1)//2+1):
        for u in range(1,(r+1)//2+1):
            for m in range(1,(r+3)//4+1):
                e=4*m*c*u-r
                if e<=0:
                    continue
                product=u*c*(e+1)
                for f in parts(product):
                    a,rem=divmod(f+u,e)
                    if rem or not a:continue
                    b,rem=divmod(product//f+c,e)
                    if rem or not b:continue
                    t,rem=divmod(r*b+c,u)
                    if not rem and a*(4*m*b*c-t)==b+c:
                        yield t,a,b,c,m,u


def typed_roots(t, ell):
    """Independently enumerate denominator triples, permitting equal entries."""
    roots = [set(), set()]
    for x in range(t//4+1, 3*t//4+1):
        shift = 4*x-t
        n = t*x
        # Every divisor of (t*x)^2 is a product of two divisors of t*x.
        # Factoring t and x separately keeps trial division small.
        factors = {a*b for a in parts(t) for b in parts(x)}
        for d in {a*b for a in factors for b in factors}:
            if d>n or (n+d)%shift:
                continue
            e = n*n//d
            if (n+e)%shift:
                continue
            y,z = (n+d)//shift,(n+e)//shift
            if y<x:
                continue
            assert 4*x*y*z == t*(x*y+y*z+x*z)
            triple = (x,y,z)
            units = [v for v in triple if v%ell]
            multiples = [v//t for v in triple if v%t==0]
            if len(units)+len(multiples)!=3 or len(units) not in (1,2):
                continue
            kind = 2-len(units)
            a,b = units if kind==0 else multiples
            h = gcd(a,b)
            a,b = a//h,b//h
            if a%ell and b%ell:
                roots[kind].update((-a*pow(b,-1,t)%t, -b*pow(a,-1,t)%t))
    return roots


def check_seventeen():
    from math import lcm
    t = 17**3
    best = {}
    for r,a,c,q in shift_rows(t):
        if r%17 not in (5,7):
            continue
        if r not in best or a*c < best[r][0]:
            best[r] = (a*c,a,c,q)
    assert sum(r%17==5 for r in best)==12
    assert sum(r%17==7 for r in best)==12
    at_prime = set.union(*typed_roots(17,17))
    assert {r for r in range(1,17) if pow(r,8,17)==16 and r not in at_prime} == {5,7}
    type_i, _ = typed_roots(t,17)
    assert {r for r in type_i if r%17 in (5,7)} == set(best)
    for r,(j,a,c,q) in sorted(best.items()):
        F = q//t
        K = lcm(24,4*j,F)
        assert gcd(t,K)==1 and (q+1)%(4*j)==0 and (a+c)%F==0
        h = 1+K*((r-1)*pow(K,-1,t)%t)
        period = K*t
        p = h+period
        assert p>q and (a*p+c)%q==0 and (p+q)%(4*j)==0
        g,b = (p+q)//(4*j),(a*p+c)//q
        x,y,z = g*j,g*b*c,p*g*a*b
        assert x<y<z and 4*x*y*z==p*(x*y+y*z+x*z)
        assert gcd(x,y,z)==g
        print(r, j, a, c, q, h, period)


if __name__ == '__main__':
    check_seventeen()
    for r,expected in [(5,{2,3,6,7,8,12}), (7,{2,5,10,11,15,18,22,23,30,44})]:
        assert {t for t,*_ in bounded_complements(r)} == expected
