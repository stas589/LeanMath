"""Construct strict Erdos-Straus triples for every N=1+2^a 3^b>2."""
from math import gcd
from random import Random
import sys
import pierpont_reduction as reduction
import pierpont_strips as strips

# (shift, fixed factor of m, fixed divisor of f^2, powers of m/f and N)
ROWS={
    (1008,433):(3534527,4368,2548,0,1),
    (3528,433):(1263,3441172,362,1,2),
    (4788,433):(30135,898414,103499,1,0),
}

def full_factors(n,s,f,z,i,j):
    t,rem=divmod(n+s,4*f)
    assert not rem
    co,rem=divmod(f*f,z)
    assert not rem
    return f*t, z*t**i*n**j, co*t**(2-i)*n**(2-j)

def check_full_rows():
    assert set(ROWS)==reduction.EXCEPTIONS
    for (a,b),row in ROWS.items():
        s,f,z,i,j=row
        M=4*f*s
        r=reduction.residue(a,b,M)
        assert s<r<M and 0<=i<=2 and 0<=j<=2
        assert reduction.residue(a+5040,b,M)==reduction.residue(a,b+5040,M)==r
        m,D,E=full_factors(r,*row)
        assert D*E==(r*m)**2
        assert (r*m+D)%s==(r*m+E)%s==0 and 2*r*m%s!=0

def close(n,row):
    s=row[0]
    m,D,E=full_factors(n,*row)
    assert (n*m+D)%s==(n*m+E)%s==0
    return (m,(n*m+min(D,E))//s,(n*m+max(D,E))//s)

def locate(a,b):
    P=120
    while True:
        u,v=a%P,b%P
        cert=reduction.choose(u,v,P)
        if cert:
            return cert
        if P==5040 and (u,v) in ROWS:
            return ("full",ROWS[u,v])
        if P==120:
            P=720
        elif P==720:
            P*=3 if (u,v) in ((185,2),(545,2)) else 7
        elif P==5040:
            P=15120
        else:
            raise AssertionError((u,v,P))

def solution(a,b):
    if min(a,b)<0 or a==b==0:
        raise ValueError("use nonnegative exponents with a+b>0")
    n=1+(2**a)*(3**b)
    if min(a,b,abs(a-b))<=1024:
        ans=strips.solution(a,b)
    else:
        cert=locate(a,b)
        kind=cert[0]
        if kind=="full":
            ans=close(n,cert[1])
        elif kind=="descent":
            k=cert[1]
            smaller=1+(2**(a//k))*(3**(b//k))
            ans=tuple(v*(n//smaller) for v in solution(a//k,b//k))
        elif kind=="scale":
            q=cert[1]
            ans=tuple(v*(n//q) for v in strips.small(q))
        elif kind=="quartic":
            c=cert[1]
            s=4*c-1
            u=2**(a//4)*3**(b//4)
            A=(u*u+2*u+2)//2
            B=(u*u-2*u+2)//2
            m=c*A*B
            for z in strips.square_divisors(c):
                for i in range(3):
                    for j in range(3):
                        d=z*A**i*B**j
                        if (1+4*d)%s==0:
                            return strips.construct(n,"inverse",s,d)
                        if (m+d)%s==0 and gcd(s,d)==1:
                            return strips.construct(n,"direct",s,d)
            raise AssertionError("uncovered quartic unit")
        else:
            _,s,d,_=cert
            if kind=="complement":
                m=(n+s)//4
                assert m*m%d==0
                kind,d="inverse",m*m//d
            ans=strips.construct(n,kind,s,d)
    assert strips.triple_ok(n,ans)
    return ans

def verify():
    strips.verify()
    for a in range(120):
        for b in range(120):
            reduction.visit(a,b,120)
    assert reduction.gaps==set(ROWS)
    check_full_rows()
    for a,b in ROWS:
        for i,j in ((0,0),(1,0),(0,1),(2,3)):
            A,B=a+5040*i,b+5040*j
            n=1+2**A*3**B
            assert strips.triple_ok(n,close(n,ROWS[a,b]))
    rng=Random(242)
    for _ in range(256):
        a,b=rng.randrange(1,14000),rng.randrange(1,14000)
        assert strips.triple_ok(1+2**a*3**b,solution(a,b))
    print("All three residual classes verified. 12 explicit closing triples and 256 further triples checked.")

if __name__=="__main__":
    if len(sys.argv)==3:
        if hasattr(sys,"set_int_max_str_digits"):
            sys.set_int_max_str_digits(0)
        print(*solution(*map(int,sys.argv[1:])))
    else:
        verify()
