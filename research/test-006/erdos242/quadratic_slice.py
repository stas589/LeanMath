"""Which strict triples at t²+c interpolate to non-even polynomial identities?"""
from itertools import combinations
from math import isqrt
from middle_envelope import prime, square_divisors


def positive_triples(n):
    assert prime(n) and n % 24 == 1
    for x in range(n//4+1, (n+1)//2):
        scale = n*x
        shift = 4*x-n
        for d in square_divisors(x):
            for f in (d, n*d, n*n*d):
                if f >= scale or (scale+f) % shift:
                    continue
                e = scale*scale//f
                if (scale+e) % shift == 0:
                    y,z=(scale+f)//shift,(scale+e)//shift
                    if x < y:
                        assert 4*x*y*z == n*(x*y + x*z + y*z)
                        yield (x,y,z)


def interpolations(n,c,row):
    for a,b in combinations(row, 2):
        r=4*a*b-n*(a+b)
        disc=c*c+4*r
        s=isqrt(disc)
        if s*s != disc or (s-c)%2:
            continue
        u=isqrt((s-c)//2)
        if u>0 and u*u*(c+u*u)==r:
            yield a,b,u


def direct_scan(p):
    rows=set()
    for x in range(p//4+1, (p+1)//2):
        s=4*x-p
        n=p*x
        for y in range(max(x+1,n//s+1), (2*n-1)//s+1):
            z,rem=divmod(n*y,s*y-n)
            if rem==0 and y<z:
                rows.add((x,y,z))
    return rows


if __name__ == "__main__":
    for t in range(4,105,4):
        p=t*t+9
        if not prime(p) or p%24!=1:
            continue
        rows=list(positive_triples(p))
        hits=[(row,cert) for row in rows for cert in interpolations(p,9,row)]
        print(t,p,len(rows),len(hits),hits[:1])
        if p==1609:
            assert set(rows)==direct_scan(p)
            assert len(rows)==27 and not hits
