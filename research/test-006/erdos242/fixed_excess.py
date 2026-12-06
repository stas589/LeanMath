"""Cross-check fixed-excess factor counts against an independent strict triple enumeration."""
from collections import Counter
from math import gcd, isqrt
from quadratic_slice import positive_triples, prime


def square_part_root(r):
    return max(k for k in range(1, isqrt(r)+1) if r % (k*k) == 0)


def factors(p, r):
    assert p > 2*r and gcd(p, 2*r) == 1
    kmax = square_part_root(r)
    modulus = 4*(r//kmax)
    product = p*p + 4*r
    result = []
    for f in range((-p)%modulus, isqrt(product)+1, modulus):
        if product % f:
            continue
        a, b = (p+f)//4, (p+product//f)//4
        c, rem = divmod(p*a*b, r)
        assert not rem and 0 < a < b < c
        assert 4*a*b*c == p*(a*b+a*c+b*c)
        k = r//gcd(a, b)
        assert kmax%k==0 and gcd(a,b,c)==r//(k*k)
        result.append((a,b,c))
    return result


if __name__ == "__main__":
    pairs = count = 0
    for p in range(73, 5001, 24):
        if not prime(p):
            continue
        expected = {}
        for a,b,c in positive_triples(p):
            r = 4*a*b-p*(a+b)
            if 0 < r <= 40 and p > 2*r:
                expected.setdefault(r, set()).add((a,b,c))
        for r in range(1, min(40,(p-1)//2)+1):
            rows = set(factors(p,r))
            assert rows == expected.get(r,set())
            assert not rows or pow(r,(p-1)//2,p)==p-1
            pairs += 1
            count += len(rows)
    print(pairs, count)
