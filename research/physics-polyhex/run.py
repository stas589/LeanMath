"""Exact lower certificate for connected sets on a twisted triangular cylinder."""
import json
import sys
import numpy as np

WIDTH = 19
MAX_OCCUPIED = 16
MAX_GROUPS = 6
NUM, DEN = 50336, 10000
SEARCH_WEIGHT = 1000 / 5033

def partitions(size, limit):
    """Restricted-growth words; a closed inner block cannot reappear."""
    words = []
    def visit(word, active, groups):
        if len(word) == size:
            words.append(tuple(word))
            return
        if groups < limit:
            visit(word + [groups], active + [groups], groups+1)
        for pos, group in enumerate(active):
            visit(word + [group], active[:pos+1], groups)
    visit([], [], 0)
    return words

def next_word(word, first, second, last, full):
    """Components of maximal occupied runs, in increasing frontier order."""
    labels = list(word)
    if full:
        joined = set()
        if first or second:
            joined.add(labels[0])
        if last:
            joined.add(labels[-1])
        joined_label = len(word)
        labels = [joined_label if x in joined else x for x in labels]
        if not last:
            labels.append(joined_label)
    if first and not second:
        removed = labels.pop(0)
        if removed not in labels:
            return None
    renumber = {}
    return tuple(renumber.setdefault(k, len(renumber)) for k in labels)

def transfer(w, cap, groups):
    top = 1 << (w-1)
    words = [partitions(r, groups) for r in range((w+1)//2+1)]
    ranks = [{v:i for i,v in enumerate(part)} for part in words]
    # Group masks by run count and the three bits that determine both local moves.
    buckets = {}
    for mask in range(1, 2*top):
        if mask.bit_count() > cap:
            continue
        r = (mask & ~(mask<<1)).bit_count()
        key = (r, bool(mask&1), bool(mask&2), bool(mask&top))
        buckets.setdefault(key, []).append(mask)
    offsets = np.zeros(2*top, dtype=np.int32)
    count = 1
    for (r,_,_,_), masks in buckets.items():
        stride = len(words[r])
        end = count + stride*len(masks)
        if end >= 2**31:
            raise ValueError("state space too large")
        offsets[masks] = np.arange(count, end, stride, dtype=np.int32)
        count = end
    empty = np.zeros(count, dtype=np.int32)
    occupied = np.zeros_like(empty)
    initial = np.zeros(count, dtype=np.float64)
    for (r,first,second,last), masks in buckets.items():
        stride = len(words[r])
        masks = np.array(masks,dtype=np.int32)
        start = int(offsets[masks[0]])
        stop = start + stride*len(masks)
        seed = initial[start:stop].reshape(-1,stride)
        weights = np.array([0.14**len(set(v)) for v in words[r]])
        populations = np.array([1.55**int(mask).bit_count() for mask in masks])
        seed[:] = populations[:,None]*weights
        for full, edges in ((False,empty),(True,occupied)):
            targets = (masks>>1) | (top if full else 0)
            base = offsets[targets]
            delta = []
            for v in words[r]:
                result = next_word(v,first,second,last,full)
                idx = -1 if result is None else ranks[len(result)].get(result,-1)
                delta.append(idx)
            delta = np.array(delta,dtype=np.int32)
            mat = edges[start:stop].reshape(-1,stride)
            np.add(base[:,None],delta,out=mat)
            mat[:,delta<0] = 0
            mat[base==0] = 0
    return empty, occupied, initial, int(offsets[top])

def verify(w, cap, groups, p, q, sweeps):
    empty, full, v, seed = transfer(w,cap,groups)
    print(f"{len(v)-1} transfer states",file=sys.stderr,flush=True)
    # Floating point only proposes a witness. Integer products decide the result.
    # Single precision suffices for the iteration; scaling to integers is exact
    # for the resulting binary floating-point numbers above the rounding threshold.
    v = v.astype(np.float32)
    nxt = np.empty_like(v)
    chunk = 262144
    for sweep in range(1,sweeps+1):
        for i in range(0,len(v),chunk):
            sl = slice(i,i+chunk)
            nxt[sl] = (v[sl]+v[empty[sl]]+SEARCH_WEIGHT*v[full[sl]])*0.5
        maximum = float(nxt.max())
        if not 0 < maximum < float("inf"):
            raise ArithmeticError("invalid candidate")
        nxt /= maximum
        v,nxt = nxt,v
        if sweep%50:
            continue
        z = np.empty(len(v), dtype=np.int64)
        for i in range(0,len(v),chunk):
            sl = slice(i,i+chunk)
            z[sl] = v[sl].astype(np.float64)*(1<<46)
        if int(z.min()) < 0 or int(z.max()) > 1<<46 or (p+q)*(1<<46) >= 1<<63:
            raise ArithmeticError("integer range")
        good = z[0]==0 and z[seed]>0
        for i in range(0,len(v),chunk):
            sl = slice(i,i+chunk)
            if np.any(p*z[empty[sl]]+q*z[full[sl]] < p*z[sl]):
                good = False
                break
        del z
        if good:
            print(f"integer witness accepted at sweep {sweep}",file=sys.stderr)
            return True
    return False

if __name__ == "__main__":
    if not verify(WIDTH, MAX_OCCUPIED, MAX_GROUPS, NUM, DEN, 1100):
        raise SystemExit("no valid certificate")
    print(json.dumps({"interval":[f"{NUM}/{DEN}","5.9047"]}))
