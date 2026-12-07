"""Small-width audit against direct connectivity of every binary prefix."""
from itertools import product

def components(sites, width):
    rest = set(sites)
    result = []
    while rest:
        seed = rest.pop()
        block = {seed}
        todo = [seed]
        while todo:
            k = todo.pop()
            for step in (1, -1, width-1, 1-width, width, -width):
                if k+step in rest:
                    rest.remove(k+step)
                    block.add(k+step)
                    todo.append(k+step)
        result.append(block)
    return result

def coded(groups, front):
    occ = start = end = 0
    for group in groups:
        a = [i for i,k in enumerate(front) if k in group]
        if not a:
            return 0
        for i in a:
            occ |= 1<<i
        for i in a[:-1]:
            start |= 1<<i
        for i in a[1:]:
            end |= 1<<i
    return occ | (start<<len(front)) | (end<<(2*len(front)))

def audit(w, steps):
    transitions = set()
    for path in product((0,1), repeat=steps):
        sites = {-1}
        for t, bit in enumerate(path):
            src = coded(components(sites,w),range(t-w,t))
            if bit:
                sites.add(t)
            dst = coded(components(sites,w),range(t+1-w,t+1))
            transitions.add((src,bit,dst))
            if not dst:
                break
    return transitions
