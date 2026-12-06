"""Finite checks for the cyclotomic residue construction."""
from functools import lru_cache
from itertools import combinations


@lru_cache(maxsize=None)
def phi_value(n, base):
    value = base**n - 1
    for divisor in range(1, n):
        if n % divisor == 0:
            factor = phi_value(divisor, base)
            value, remainder = divmod(value, factor)
            assert remainder == 0
    return value


def digit_exponents(prime, precision, positions, unit):
    modulus = prime**precision
    value = 1
    for j, following in zip(positions, positions[1:] + [precision]):
        step = 1 + prime**j
        local = prime**following
        for exponent in range(prime**(following - j)):
            if (value * pow(step, exponent, local) - unit) % local == 0:
                value = value * pow(step, exponent, modulus) % modulus
                break
        else:
            raise AssertionError("digit increment was not attainable")
    assert value == unit


def main():
    tags = (7, 11, 13)
    checks = 0
    for prime in (5, 17, 19):
        for d in (1, 3, 5):
            for left, right in combinations(tags, 2):
                new = phi_value(2*d*left*right, prime)
                assert new % 4 == 1
                assert (new - phi_value(2*d, prime)) % prime**6 == 0
                checks += 1
    digits = 0
    for prime, precision in ((5, 5), (7, 4), (17, 3)):
        for unit in range(1, prime**precision, prime):
            digit_exponents(prime, precision, [j for j in (1, 3) if j < precision], unit)
            digits += 1
    print(f"{checks} exact cyclotomic values and {digits} principal units verified")


if __name__ == "__main__":
    main()
