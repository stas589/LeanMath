"""Compute a single modulus for fourth-power deformations of the Pierpont proof."""
from math import gcd,lcm
from collections import Counter
import pierpont_strips as strips
import pierpont_reduction as reduction
from all_pierpont import ROWS, check_full_rows, close, locate

def compute():
    M=8*3*5*7*11*61
    stats=Counter()
    def add(q):
        nonlocal M
        M=lcm(M,q)
    def endpoint(kind,s,d,f,extra):
        assert s>2 and f*f%d==0
        return 4*(lcm(f,s) if extra else f)
    def strip(t,base,fix,i,P):
        kind=t[0]
        if kind=="split":
            k=len(t[1])
            for j,child in enumerate(t[1]):
                strip(child,base,fix,i+P*j,P*k)
            return
        strips.check_leaf(base,fix,i,P,t)
        stats["boundary rows"]+=1
        if kind=="scale":add(t[1])
        elif kind=="cube":
            assert base==3 and fix==3 and i%3==P%3==0
        else:
            assert kind in ("direct","inverse","lastDirect","lastInverse")
            add(endpoint(*t,kind in ("direct","lastDirect")))
    for a in range(3,12):
        for b in range(2,12):
            n=1+2**a*3**b
            assert strips.triple_ok(n,strips.small(n))
            add(n)
    for base in (2,3):
        for fix in range(2 if base==2 else 3,12):
            for i in range(10,730):
                strip(strips.verified_tree(base,fix,i),base,fix,i,720)
    def walk(a,b,P):
        cert=reduction.choose(a,b,P)
        if cert:
            kind=cert[0]
            reduction.check(a,b,P,cert)
            stats["plane rows"]+=1
            if kind=="descent":
                assert any(a%q==b%q==P%q==0 for q in (3,5,7))
            elif kind=="quartic":
                add(4*cert[1]-1)
            else:
                if kind=="scale":q=cert[1]
                else:q=endpoint(*cert,kind in ("complement","direct"))
                A=a+P*max(0,(12-a+P-1)//P)
                B=b+P*max(0,(12-b+P-1)//P)
                orig=reduction.residue(reduction.first_large(a,P),reduction.first_large(b,P),q)
                assert reduction.residue(A,B,q)==reduction.residue(A+P,B,q)==reduction.residue(A,B+P,q)==orig
                add(q)
            return
        if P==5040 and (a,b) in ROWS:
            s,f,_,_,_=ROWS[a,b]
            add(4*f*s)
            return
        if P==120:k=6
        elif P==720:k=3 if (a,b) in ((185,2),(545,2)) else 7
        elif P==5040:k=3
        else:raise ValueError((a,b,P))
        for i in range(k):
            for j in range(k):
                walk(a+i*P,b+j*P,P*k)
    for a in range(120):
        for b in range(120):
            walk(a,b,120)
    check_full_rows()
    return M,stats

def odd_scale(g):
    d=1
    for q in (3,5,7):
        while g%q==0:
            d*=q
            g//=q
    return d

def solution(a,b,U,M):
    assert a+b>0 and min(a,b)>=0 and U>0 and U%M==1
    e=4*odd_scale(gcd(a,b))
    n=1+2**a*3**b*U**e
    if a<2:
        ans=strips.small(n)
    elif a==2:
        ans=strips.construct(n,"inverse",3,2)
    elif b==0:
        if a%2:ans=tuple(v*(n//3) for v in strips.small(3))
        else:ans=((n+1)//3,n,n*((n+1)//3))
    elif b==1:
        if n%7==0 or n%5==0 or n%61==0:
            q=next(q for q in (7,5,61) if n%q==0)
            ans=tuple(v*(n//q) for v in strips.small(q))
        elif n%5==2:ans=strips.construct(n,"inverse",3,5)
        elif n%5==3:ans=strips.construct(n,"inverse",7,5)
        elif n%7==6:ans=strips.construct(n,"inverse",7,(n+7)//4)
        else:
            assert a%4==0
            return quartic_triple(n,3,2**(a//4)*U)
    elif max(a,b)<12:
        n0=1+2**a*3**b
        ans=tuple(v*(n//n0) for v in strips.small(n0))
    else:
        if min(a,b)>=12:
            cert=locate(a,b)
        else:
            base,fixed,m=(2,b,a) if b<12 else (3,a,b)
            P=720
            i=10+(m-10)%P
            cert=strips.verified_tree(base,fixed,i)
            while cert[0]=="split":
                k=len(cert[1])
                j=(m-i)//P%k
                cert=cert[1][j]
                i+=P*j
                P*=k
        kind=cert[0]
        if kind=="full":
            ans=close(n,cert[1])
        elif kind=="descent":
            q=next(q for q in (3,5,7) if cert[1]%q==0)
            lower=solution(a//q,b//q,U,M)
            n0=1+2**(a//q)*3**(b//q)*U**(e//q)
            assert n%n0==0
            ans=tuple(v*(n//n0) for v in lower)
        elif kind=="scale":
            q=cert[1]
            ans=tuple(v*(n//q) for v in strips.small(q))
        elif kind=="cube":
            t=2*3**(b//3)*U**(e//3)
            assert n==1+t**3
            ans=tuple(v*(t*t-t+1) for v in strips.small(t+1))
        elif kind=="quartic":
            return quartic_triple(n,cert[1],2**(a//4)*3**(b//4)*U**(e//4))
        else:
            _,s,d,_=cert
            if kind=="complement":
                m=(n+s)//4
                assert m*m%d==0
                kind,d="inverse",m*m//d
            ans=strips.construct(n,kind,s,d)
    assert strips.triple_ok(n,ans)
    return ans

def quartic_triple(n,c,u):
    s=4*c-1
    A=(u*u+2*u+2)//2
    B=(u*u-2*u+2)//2
    m=c*A*B
    assert 4*m==n+s
    for z in strips.square_divisors(c):
        for i in range(3):
            for j in range(3):
                d=z*A**i*B**j
                if (1+4*d)%s==0:
                    return strips.construct(n,"inverse",s,d)
                if (m+d)%s==0 and gcd(s,d)==1:
                    return strips.construct(n,"direct",s,d)
    raise AssertionError("quartic residue missing")

if __name__=="__main__":
    M,stats=compute()
    print(M)
    print("digits",len(str(M)),dict(stats))
    for a,b in [(0,2),(1,3),(2,5),(3,0),(6,0),(4,1),(24,1),(12,1),(5,5),
                (3,120),(4,721),(227,2),(18,15),(35,50),(49,77),(185,122),
                (1008,433),(3528,433),(4788,433)]:
        solution(a,b,1+M,M)
    print("19 exact deformed triples checked")
