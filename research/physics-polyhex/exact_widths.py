"""Generate exact fixed-size counts and rational series for small cylinders."""
from collections import deque
from itertools import product
import sympy as sp

def step(state, occupied):
    labels=list(state)
    if occupied:
        joined={labels[k] for k in (0,1,-1)}-{0}
        new=max(labels)+1
        labels=[new if lab in joined else lab for lab in labels]+[new]
    else:
        labels.append(0)
    removed=labels.pop(0)
    if removed and removed not in labels:
        return None
    ids={0:0}
    return tuple(ids.setdefault(lab,len(ids)) for lab in labels)

def graph(w):
    seed=(0,)*(w-1)+(1,)
    states=[seed]
    ids={seed:0}
    edges=[]
    for state in states:
        row=[]
        for occupied in (False,True):
            nxt=step(state,occupied)
            if nxt is not None and nxt not in ids:
                ids[nxt]=len(states)
                states.append(nxt)
            row.append(None if nxt is None else ids[nxt])
        edges.append(row)
    return states,edges

def series(w):
    states,edges=graph(w)
    x=sp.Symbol("x")
    n=len(states)
    mat=sp.eye(n)
    terminal=sp.zeros(n,1)
    for i,(state,row) in enumerate(zip(states,edges)):
        terminal[i]=int(state[-1]!=0 and max(state)==1)
        for j,weight in zip(row,(1,x)):
            if j is not None:
                mat[i,j]-=weight
    # Cramer's rule, unit numerator vector selecting the singleton seed.
    den=mat.det(method="domain-ge")
    mat[:,0]=terminal
    return sp.factor(x*mat.det(method="domain-ge")/den)

def counts(w,limit):
    steps=(1,w-1,w,-1,1-w,-w)
    animals={(0,)}
    result=[1]
    for _ in range(1,limit):
        larger=set()
        for shape in animals:
            for a,d in product(shape,steps):
                b=a+d
                if b not in shape:
                    offset=min(0,b)
                    larger.add(tuple(sorted(v-offset for v in (*shape,b))))
        animals=larger
        result.append(len(animals))
    return result

if __name__=="__main__":
    x=sp.Symbol("x")
    for w in (3,4,5):
        g=series(w)
        c=counts(w,7)
        assert [sp.expand(g.series(x,0,8).removeO()).coeff(x,i) for i in range(1,8)]==c
        print(w,g,c,flush=True)
    ref=[1,3,11,44,186,814,3652]
    for w in range(4,9):
        c=counts(w,min(w-1,7))
        assert c==ref[:len(c)]
        print('planar agreement',w,c)
