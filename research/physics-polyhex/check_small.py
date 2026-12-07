"""Audit each Python transfer edge visited by binary prefixes of length twelve."""
from itertools import product
from run import partitions, transfer
from sanity import components

def check(w):
    empty, full, _, seed = transfer(w,w,w)
    # Independently associate state IDs with physical frontier partitions.
    buckets = {}
    for mask in range(1,1<<w):
        bits = [bool(mask & (1<<j)) for j in range(w)]
        runs = sum(bit and (j==0 or not bits[j-1]) for j,bit in enumerate(bits))
        buckets.setdefault((runs,bits[0],bits[1],bits[-1]),[]).append(mask)
    ids = {}
    for key,masks in buckets.items():
        for mask in masks:
            for word in partitions(key[0],w):
                ids[mask,word] = 1+len(ids)
    seen=set()
    for path in product((0,1), repeat=12):
        sites={-1}
        state=seed
        for t,bit in enumerate(path):
            if bit:
                sites.add(t)
            blocks=components(sites,w)
            front=list(range(t+1-w,t+1))
            groups=[next((i for i,b in enumerate(blocks) if k in b),None) for k in front]
            if len(set(groups)-{None}) < len(blocks):
                expected=0
            else:
                mask=sum(1<<j for j,g in enumerate(groups) if g is not None)
                labels={}
                word=tuple(labels.setdefault(g,len(labels)) for j,g in enumerate(groups)
                           if g is not None and (not j or groups[j-1]!=g))
                expected=ids.get((mask,word),0)
            assert int((empty,full)[bit][state])==expected,(w,state,bit,expected)
            seen.add((state,bit))
            state=expected
            if not state: break
    print(w,len(seen))

if __name__=='__main__':
    for w in range(3,8):
        check(w)
