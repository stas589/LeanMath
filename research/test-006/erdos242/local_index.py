"""Finite search for constant-parameter solutions in two compatible congruences."""
from math import gcd


def split(n, ell):
    power = 1
    while n % ell == 0:
        n //= ell
        power *= ell
    return n, power


def divisors(n):
    from math import isqrt
    small = [k for k in range(1, isqrt(n)+1) if n % k == 0]
    return small + [n//k for k in reversed(small) if k*k != n]


def divides_linear(m, a, c, ell, r):
    # Evaluate m | ap+c with p = r at ell and p = 1 elsewhere.
    other, power = split(m, ell)
    return (a+c) % other == 0 and (a*r+c) % power == 0


def templates(j, ell, r):
    for a in divisors(j):
        c = j//a
        if gcd(a, c) != 1:
            continue
        if a < c:
            for t in divisors(a+c):
                if divides_linear(4*j, 1, t, ell, r):
                    yield ('direct', a, c, t)
        fixed = split(a+c, ell)[0]*split(a*r+c, ell)[1]
        for k in divisors(fixed):
            if divides_linear(4*j, 1, k, ell, r):
                yield ('shift', a, c, k)
            if a < k and divides_linear(4*j*k, a+k, c, ell, r):
                yield ('complement', a, c, k)


def check_thresholds():
    expected = {
        5: {2: 2, 3: 2},
        7: {3: 2, 5: 2, 6: 1},
        11: {2: 36, 6: 36, 7: 3, 8: 3, 10: 1},
        13: {2: 18, 5: 5, 6: 2, 7: 18, 8: 5, 11: 2},
    }
    for ell, bounds in expected.items():
        assert set(bounds) == {r for r in range(1, ell)
                               if pow(r, (ell-1)//2, ell) == ell-1}
        for r, limit in bounds.items():
            assert all(not list(templates(j, ell, r)) for j in range(1, limit))
            choices = list(templates(limit, ell, r))
            assert choices
            print(ell, r, limit, choices)


if __name__ == '__main__':
    check_thresholds()
