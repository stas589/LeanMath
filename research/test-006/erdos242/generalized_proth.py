"""Construct ordered Erdős–Straus triples for N=3*(46970*j+2)**m+1."""
from itertools import product


def at_shift(n, s, d):
    x, rem = divmod(n + s, 4)
    assert rem == 0
    e, rem = divmod(x*x, d)
    assert rem == 0 and (4*d + 1) % s == 0
    y, r = divmod(n*x + e, s)
    z, t = divmod(n*x + n*n*d, s)
    assert r == t == 0
    return x, y, z


def scaled(n, q, triple):
    k, rem = divmod(n, q)
    assert rem == 0
    return tuple(k*v for v in triple)


def solve(j, m):
    if min(j, m) < 0:
        raise ValueError("j and m must be nonnegative")
    b = 46970*j + 2
    n = 3*b**m + 1
    if m == 0:
        result = (2, 3, 6)
    elif m == 1 or n % 7 == 0:
        result = scaled(n, 7, (2, 15, 210))
    elif n % 5 == 0:
        result = scaled(n, 5, (2, 4, 20))
    elif n % 5 == 2:
        result = at_shift(n, 3, 5)
    elif n % 5 == 3:
        result = at_shift(n, 7, 5)
    elif n % 7 == 6:
        result = at_shift(n, 7, (n + 7)//4)
    elif n % 61 == 0:
        result = scaled(n, 61, (16, 326, 159088))
    else:
        assert m % 4 == 0
        u = b**(m//4)
        a = (u*u + 2*u + 2)//2
        c = (u*u - 2*u + 2)//2
        x = 3*a*c
        d = next(d for d in (a, c, x, 9*a*a*c, 9*a*c*c) if (1+4*d) % 11 == 0)
        result = at_shift(n, 11, d)
    x, y, z = result
    assert 0 < x < y < z and 4*x*y*z == n*(x*y + x*z + y*z)
    return result


if __name__ == "__main__":
    for j, m in product(range(5), range(241)):
        solve(j, m)
    print("1205 reconstructed triples verified")
