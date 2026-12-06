"""Check the envelope on strict triples by splitting a difference of products."""
from math import isqrt


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def square_divisors(n):
    divs = [1]
    d = 2
    while d*d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            divs = [v*d**i for v in divs for i in range(2*e+1)]
        d += 1
    if n > 1:
        divs = [v*n**i for v in divs for i in range(3)]
    return divs


def check(limit):
    counts = [0, 0]
    equalities = []
    cache = {x: square_divisors(x) for x in range(1, limit//2+1)}
    for p in range(25, limit+1, 24):
        if not prime(p):
            continue
        counts[0] += 1
        for x in range(p//4+1, (p+1)//2):
            s = 4*x-p
            n = p*x
            for d in cache[x]:
                for f in (d, d*p, d*p*p):
                    if f >= n or (f+n)%s:
                        continue
                    e = n*n//f
                    if (e+n)%s:
                        continue
                    y, z = (f+n)//s, (e+n)//s
                    if x >= y:
                        continue
                    assert 4*x*y*z == p*(x*y + x*z + y*z)
                    counts[1] += 1
                    # 2p times U+10, compared after squaring.
                    lhs = p*(p+23)-6*y
                    assert lhs > 0 and lhs*lhs >= 20*p*p*(p+23)
                    if lhs*lhs == 20*p*p*(p+23):
                        equalities.append((p,x,y,z))
    return counts, equalities


if __name__ == "__main__":
    print(check(5000))
