"""Enumerate fixed-height and fixed-last failures and their quadratic obstructions."""
from math import gcd, isqrt
from fixed_excess import square_part_root
from quadratic_slice import prime


def prime_powers(n):
    p=2
    while p*p<=n:
        e=0
        while n%p==0:
            n//=p
            e+=1
        if e:
            yield p,e
        p+=1
    if n>1:
        yield n,1


def test(p,kind,a):
    if kind=="height":
        n=4*a*p+1
        m=4*(a//square_part_root(a))
        target=-1%m
        power=1
        assert isqrt(n)**2!=n
    else:
        n=(a*p+1)//4
        m=a
        target=-n%m
        power=2
    divs={1}
    subgroup={x*x%m for x in range(m) if gcd(x,m)==1}
    for q,e in prime_powers(n):
        divs={x*pow(q,j,m)%m for x in divs for j in range(e*power+1)}
        subgroup.update({x*q%m for x in subgroup})
    fail=target not in divs
    obstruction=m-1 not in subgroup
    assert not obstruction or fail
    return fail,obstruction


if __name__=="__main__":
    primes=[p for p in range(73,50001,24) if prime(p)]
    for kind,values in (("height",(1,2,3,5,7)),("last",(3,7,11,15,19))):
        for a in values:
            results=[test(p,kind,a) for p in primes]
            failures=sum(row[0] for row in results)
            print(kind,a,len(primes),failures,failures-sum(row[1] for row in results))
