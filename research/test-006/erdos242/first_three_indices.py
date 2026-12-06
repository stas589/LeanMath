"""Cross-check prime-factor obstructions against the normalized triple search."""
from math import isqrt
from gcd_frontier import primes, candidates


def factors(n):
    result = []
    for r in primes:
        if r > isqrt(n):
            break
        if n % r == 0:
            result.append(r)
            while n % r == 0:
                n //= r
    if n > 1:
        result.append(n)
    return result


def lower_maximum(p, n):
    weights = [r if r % 8 == 5 else 3*r
               for r in factors(n) if r % 8 in (5, 7)]
    if not weights:
        return 0
    b = min(weights)
    assert n % b == 0 and b % 8 == 5
    return (p+n//b)//8


def third_blocked(n):
    residues = {r % 12 for r in factors(n)}
    return residues <= {1, 5} or residues <= {1, 7}


def census():
    misses = [0, 0, 0]
    first = None
    for p in primes:
        if p % 24 != 1:
            continue
        row1 = all(r % 4 == 1 for r in factors((p+1)//2))
        best2 = max(lower_maximum(p, p+2), lower_maximum(p, 2*p+1))
        row3 = third_blocked((p+3)//4) and third_blocked((3*p+1)//4)
        checks = [max((g for g, _ in candidates(p, j)), default=0) for j in (1, 2, 3)]
        assert (checks[0] == 0) == row1 and checks[1] == best2
        assert (checks[2] == 0) == row3
        for i in range(3):
            misses[i] += not any(checks[:i+1])
        if first is None and not any(checks):
            first = p
    print('No success through normalized index 1, 2, 3:', misses)
    print('First prime missing all three:', first)


if __name__ == '__main__':
    census()
