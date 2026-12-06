"""Cross-check the factor height identity against a full strict-triple scan."""
from math import isqrt
from fixed_excess import square_part_root
from quadratic_slice import prime, positive_triples


def height_rows(p, h):
    n = 4*h*p + 1
    modulus = 4*(h//square_part_root(h))
    for f in range(modulus-1, isqrt(n)+1, modulus):
        e, r = divmod(n, f)
        if r or e <= f:
            continue
        a,b = (f+1)//4, (e+1)//4
        x, rem = divmod(a*b,h)
        assert not rem and x<p*a<p*b and 4*f*p*b == p*(4*h*p+1+f)
        yield x,p*a,p*b


if __name__ == "__main__":
    total = 0
    for p in range(73,5001,24):
        if not prime(p):
            continue
        found = {row for h in range(1,41) for row in height_rows(p,h)}
        expected = set()
        for x,y,z in positive_triples(p):
            if y%p or z%p:
                continue
            h,rem = divmod((y//p)*(z//p),x)
            assert rem == 0
            if h<=40:
                expected.add((x,y,z))
        assert found==expected
        total += len(found)
    print(total)
