"""Finite audit for a uniform twelfth-power factor at all shifted 3-smooth inputs."""
from math import gcd,lcm
from collections import Counter
import pierpont_reduction as reduction
from pierpont_reduction import pool,residue,first_large,quartic_orbit,square_divisors
from pierpont_multiplier import compute
from pierpont_strips import construct,small,triple_ok
from all_pierpont import ROWS

def choose_cubic(a,b,P):
    if a%3==b%3==P%3==0:
        return ("cube",)
    assert P%4==0
    c=2**(a%4)*3**(b%4)
    s=4*c-1
    if gcd(6,s)==1:
        u=pow(2,a//4,s)*pow(3,b//4,s)%s
        if quartic_orbit(c,u,pow(2,P//4,s),pow(3,P//4,s)):
            return ("quartic",c)
    T,qs=pool(P)
    n=residue(first_large(a,P),first_large(b,P),T)
    for q in qs:
        if n%q==0:
            return ("scale",q)
    for s in range(3,2501,4):
        for last in (False,True):
            m=(s*n+1)//4 if last else (n+s)//4
            f=gcd(m,T//4)
            for d in square_divisors(f):
                if (1+4*d)%s==0:
                    return ("last" if last else "inverse",s,d,f)
                if not last and T%(4*s)==0 and gcd(s,d)==1:
                    if (m+d)%s==0:
                        return ("direct",s,d,f)
                    if (n*n+4*d)%s==0:
                        return ("complement",s,d,f)
    return None

def cube(t):
    assert t>1 and t%5!=0
    n=t**3+1
    if t%2:
        xyz=small(n)
    elif t%4==2:
        f=t+1
        xyz=tuple(v*(n//f) for v in small(f))
    elif t%5==1:
        xyz=construct(n,"inverse",3,5)
    elif t%5==2:
        f=t*t-t+1
        xyz=tuple(v*(t+1) for v in construct(f,"inverse",7,5))
    elif t%5==3:
        xyz=construct(n,"inverse",7,5)
    else:
        xyz=tuple(v*(n//5) for v in small(5))
    assert triple_ok(n,xyz)
    return xyz

def verify():
    M,_=compute()
    old=M
    stats=Counter()
    def walk(a,b,P):
        nonlocal M
        t=choose_cubic(a,b,P)
        if t:
            kind=t[0]
            stats[kind]+=1
            if kind=="cube":
                assert a%3==b%3==P%3==0
                return
            reduction.check(a,b,P,t)
            if kind=="quartic":
                M=lcm(M,4*t[1]-1)
                return
            if kind=="scale":q=t[1]
            else:
                _,s,d,f=t
                q=4*(lcm(s,f) if kind in ("direct","complement") else f)
            A=a+P*max(0,(12-a+P-1)//P)
            B=b+P*max(0,(12-b+P-1)//P)
            assert residue(A,B,q)==residue(A+P,B,q)==residue(A,B+P,q)==residue(first_large(a,P),first_large(b,P),q)
            M=lcm(M,q)
            return
        if P==5040 and (a,b) in ROWS:
            stats["full"]+=1
            return
        if P==120:k=6
        elif P==720:k=3 if (a,b) in ((185,2),(545,2)) else 7
        elif P==5040:k=3
        else:raise ValueError((a,b,P))
        for i in range(k):
            for j in range(k):
                walk(a+i*P,b+j*P,P*k)
    for a in range(120):
        for b in range(120):walk(a,b,120)
    for t in range(2,5001):
        if t%5:cube(t)
    print("modulus multiplier",M//old,"digits",len(str(M)),"rows",dict(stats))
    return M

if __name__=="__main__":
    verify()
