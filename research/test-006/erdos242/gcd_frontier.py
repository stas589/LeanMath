"""Exact maximum gcd of strict triples, via the normalized first denominator."""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt

LIMIT = 10**7


def primes_through(n):
    sieve = bytearray(b'\x01') * (n + 1)
    sieve[:2] = bytes(2)
    for q in range(2, isqrt(n) + 1):
        if sieve[q]:
            sieve[q*q::q] = bytes((n-q*q)//q + 1)
    return [q for q in range(2, n+1) if sieve[q]]


primes = primes_through(LIMIT)


@lru_cache(maxsize=16384)
def divisors(n):
    ds = [1]
    for q in primes:
        if q*q > n:
            break
        if n % q:
            continue
        base = list(ds)
        power = 1
        while n % q == 0:
            power *= q
            n //= q
            ds.extend(d*power for d in base)
    if n > 1:
        ds += [d*n for d in ds]
    return ds


def candidates(p, j):
    for a in divisors(j):
        c = j//a
        if gcd(a, c) != 1:
            continue
        # The two p-multiples have free ratio a:c.
        if a < c:
            for t in divisors(a+c):
                g, rem = divmod(p+t, 4*j)
                if rem == 0:
                    k = (a+c)//t
                    yield g, (g*j, p*g*a*k, p*g*c*k)
        # One p-multiple; the first normalized denominator is ac.
        n = p*a+c
        for q in divisors(n):
            g, rem = divmod(p+q, 4*j)
            if rem:
                continue
            b = n//q
            if a < b and c < p*a:
                yield g, (g*j, g*b*c, p*g*a*b)


def frontier(p):
    best = first = 0
    witnesses = []
    j = 1
    while 2*max(best, 1)*j < p:
        for g, xyz in candidates(p, j):
            x, y, z = xyz
            assert 0 < x < y < z and 4*x*y*z == p*(x*y+y*z+x*z)
            assert gcd(x, y, z) == g and x == j*g
            if first == 0:
                first = j
            if g > best:
                best, witnesses = g, []
            if g == best:
                witnesses.append(xyz)
        j += 1
    return best, first, witnesses


def check_upper_band(p, minimum):
    """Scan gcds from a proposed maximum upwards without factoring linear forms."""
    hits = set()
    for j in range(1, (p-1)//(2*minimum)+1):
        for a in range(1, j+1):
            if j % a:
                continue
            c = j//a
            for g in range(max(minimum, p//(4*j)+1), (p-1)//(2*j)+1):
                shift = 4*j*g-p
                for numerator, direct in ((a+c, True), (p*a+c, False)):
                    if numerator % shift:
                        continue
                    b = numerator//shift
                    if direct:
                        xyz = (g*j, p*g*a*b, p*g*c*b)
                    else:
                        xyz = (g*j, g*c*b, p*g*a*b)
                    x, y, z = xyz
                    if x < y < z and gcd(x, y, z) == g:
                        assert 4*x*y*z == p*(x*y+y*z+x*z)
                        hits.add(xyz)
    return hits


def census():
    hist = Counter()
    low = None
    reordered = []
    total = 0
    for p in primes:
        if p % 24 != 1:
            continue
        if p > 10**6 and total == 9732:
            assert dict(hist) == {1:4719, 2:4420, 3:342, 4:123, 5:98, 6:28, 9:2}
            assert low[:3] == (345601, 9609, 9) and not reordered
            assert check_upper_band(low[0], low[1]) == set(low[3])
        g, first, triples = frontier(p)
        assert g
        total += 1
        hist[p//(4*g)+1] += 1
        if low is None or g*low[0] < low[1]*p:
            low = (p, g, first, triples)
        if all(x//g != first for x, _, _ in triples):
            reordered.append((p, g, first, triples[0][0]//g))
    assert total == 82887 and low[:3] == (5101441, 140468, 11)
    assert hist == {1:43345, 2:35419, 3:2656, 4:742, 5:519, 6:188,
                    7:5, 8:6, 9:6, 10:1}
    assert len(reordered) == 9
    assert check_upper_band(low[0], low[1]) == set(low[3])
    print("primes", total, "least g/p", low)
    print("least integral H for 4Hg>p", sorted(hist.items()))
    print("maximum never at first normalized index", len(reordered), reordered)


if __name__ == "__main__":
    census()
