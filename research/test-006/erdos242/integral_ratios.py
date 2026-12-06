"""Smallest uniform bound on an integral free ratio for hard primes up to 10^7."""
from math import gcd, isqrt

LIMIT = 10**7


def hard_primes(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if sieve[q]:
            sieve[q*q::q] = bytes((limit - q*q)//q + 1)
    return sieve[1::24]


def divisors(n):
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            yield d
            if d*d != n:
                yield n//d


def verify(p, b, t, direct):
    assert b % p and (b + 1) % t == 0
    k = (b + 1)//t
    if direct:
        m, rem = divmod(p + t, 4*b)
        w, g = b*m, p*k*m
    else:
        m, rem = divmod(1 + p*t, 4*b)
        w, g = p*b*m, k*m
    x, y, z = sorted((w, g, g*b))
    assert rem == 0 and 0 < x < y < z
    assert 4*x*y*z == p*(x*y + x*z + y*z)


def cover(limit):
    unseen = hard_primes(limit)
    total = left = sum(unseen)
    for b in range(2, (7*limit + 1)//20 + 1):
        modulus = 4*b
        h = gcd(24, modulus)
        step = modulus//h
        for t in divisors(b + 1):
            if t % 4 != 3:
                continue
            for direct, r in [(True, -t), (False, -pow(t, -1, modulus))]:
                if (r - 1) % h:
                    continue
                start = (r - 1)//h * pow(24//h, -1, step) % step
                block = unseen[start::step]
                j = block.find(1)
                while j != -1:
                    p = 24*(start + step*j) + 1
                    verify(p, b, t, direct)
                    left -= 1
                    if left == 0:
                        return total, b, p, t, direct
                    j = block.find(1, j + 1)
                unseen[start::step] = bytes(len(block))
    raise ValueError(f"{left} hard primes have no witness")


if __name__ == "__main__":
    result = cover(LIMIT)
    print(result)
    assert result == (82887, 6333, 7444441, 3167, True)
