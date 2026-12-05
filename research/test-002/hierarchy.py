"""Enumerate dyadic orders, up to XOR translation of the first label to 0."""
from collections import Counter
from pathlib import Path
import subprocess

def orders(start, size):
    if size == 1:
        return [(start,)]
    half = size // 2
    left, right = orders(start, half), orders(start + half, half)
    return [s for a in left for b in right for s in (a+b, b+a)]

root = Path(__file__).resolve().parent
hist = Counter()
for order in orders(0, 16):
    if order[0] != 0:
        continue
    male = "".join(format(x,"x") for x in order)
    output = subprocess.check_output([root/"direct-local", male, male[::-1]], text=True)
    hist[int(output.split()[2])] += 16
assert sum(hist.values()) == 2**15
for value, multiplicity in sorted(hist.items(),reverse=True):
    print(value, multiplicity)
