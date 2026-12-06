"""Enumerate triples containing the ratio 1:b by factoring a two-variable equation."""

from math import gcd, isqrt


def divisors(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d * d != n:
                yield n // d


def triples(p, j, b):
    # (4w-N)(4bg-N(b+1)) = N²(b+1), with p not dividing b+1.
    assert (b + 1) % p
    n = p**j
    total = n * n * (b + 1)
    result = set()
    for t in divisors(b + 1):
        for i in range(2*j + 1):
            factor = t * p**i
            w, rem_w = divmod(n + factor, 4)
            g, rem_g = divmod(n*(b+1) + total//factor, 4*b)
            if rem_w or rem_g:
                continue
            row = tuple(sorted((w, g, b*g)))
            x, y, z = row
            assert 0 < x < y < z and 4*x*y*z == n*(x*y + x*z + y*z)
            result.add(row)
    return result


if __name__ == "__main__":
    for p, k, h in [(73, 3, 7), (97, 3, 7), (73, 5, 11), (241, 3, 7)]:
        if (p**k + 1) % h:
            continue
        b = (p**k + 1)//h
        assert h % 4 == 3 and (b + 1) % p and b > 2*p**(k//2) + 1
        for j in range(1, 6*k+1):
            rows = triples(p, j, b)
            assert len(rows) == 2*((j+k)//(2*k))
            assert sum(gcd(*row) % p != 0 for row in rows) == 2*(j % (2*k) == k)
        print(p, k, h, b, 6*k)
