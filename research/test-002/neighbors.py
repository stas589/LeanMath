"""Count stable matchings for every one-transposition neighbor at n=16."""
import csv
from itertools import combinations
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent
seed = "0123456789abcdef"
with (root/"neighbors.csv").open("w") as stream:
    writer = csv.writer(stream)
    writer.writerow(["mode","i","j","male","female","stable"])
    for i,j in combinations(range(16),2):
        order=list(seed)
        order[i],order[j]=order[j],order[i]
        altered="".join(order)
        for mode,male,female in [("one",altered,seed[::-1]),("both",altered,altered[::-1])]:
            result=subprocess.check_output([root/"direct-local",male,female],text=True)
            a,b,n=result.split()
            assert (a,b)==(male,female)
            writer.writerow([mode,i,j,a,b,int(n)])
