"""Look for hard primes whose first normalized index reaches the least nonresidue."""
from math import gcd
from fractions import Fraction
from collections import Counter
from gcd_frontier import candidates, primes, divisors
from sys import argv


def sieve_classes():
    # Coordinates are indices k in p=24k+1. A fixed small shift gives a
    # rigorous solution here for p>1000; smaller p are checked separately.
    out = set()
    for j in range(1, 11):
        for a in divisors(j):
            c = j//a
            if gcd(a, c) > 1:
                continue
            for q in range(3, 1000, 4):
                if gcd(q, 4*j)>1:
                    continue
                m = 4*j*q
                h = (4*j*((q-pow(a,-1,q)*c)*pow(4*j,-1,q)%q)-q)%m
                d = gcd(m,24)
                if (h-1)%d:
                    continue
                step = m//d
                root = (h-1)//d*pow(24//d,-1,step)%step
                out.add((root,step))
    return sorted(out, key=lambda row: row[1])


def raw_hit(p, j):
    """The two alternatives of RawIndex.scale_iff, with all d | j²."""
    for d in divisors(j*j):
        values = [p*j+d]
        if d < j:
            values.append(j+d)
        for n in values:
            for q in divisors(n):
                if q < p and (p+q) % (4*j) == 0:
                    return True
    return False


def search(lo,hi,only_ell=None,records=False):
    assert lo>1000 and hi <= primes[-1]**2
    fixed=sieve_classes()
    checked=0
    histogram=Counter()
    record=Fraction(0)
    first=None
    for start in range((lo-1+23)//24, (hi-1)//24+1, 500000):
        stop=min(start+500000,(hi-1)//24+1)
        n=stop-start
        possible=bytearray([1])*n
        for root,step in fixed:
            off=(root-start)%step
            if off<n:
                possible[off::step]=bytes((n-1-off)//step+1)
        for q in primes:
            if q<5:
                continue
            if q*q>24*(stop-1)+1:
                break
            root=-pow(24,-1,q)%q
            off=(root-start)%q
            if 24*(start+off)+1==q:
                off+=q
            if off<n:
                possible[off::q]=bytes((n-1-off)//q+1)
        for i in range(n):
            if not possible[i]:
                continue
            p=24*(start+i)+1
            ell=next(r for r in primes if pow(r,(p-1)//2,p)==p-1)
            if ell<11 or (only_ell is not None and ell != only_ell):
                continue
            checked+=1
            assert ell*p+ell < primes[-1]**2
            if all(not any(candidates(p,j)) for j in range(1,ell)):
                j=ell
                while not any(candidates(p,j)):
                    j+=1
                    assert 2*j<p and j*p+j < primes[-1]**2, "no verified witness in search range"
                assert all(not raw_hit(p, k) for k in range(1, j))
                assert raw_hit(p, j)
                if first is None:
                    first=(p,ell,j)
                histogram[ell,j]+=1
                print('exception',p,ell,j,flush=True)
                if Fraction(j,ell)>record:
                    record=Fraction(j,ell)
                    print('record',p,ell,j,record,flush=True)
                if not records:
                    return
    print('interval',lo,hi,'searched after sieving',checked,'first',first,'counts',sorted(histogram.items()))


if __name__=='__main__':
    search(int(argv[1]),int(argv[2]),(int(argv[3]) or None) if len(argv)>3 else None, len(argv)>4 and argv[4]=='all')
