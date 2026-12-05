# Stable cuts for opposite edge rankings

[StableCuts.lean](StableCuts.lean) formalizes four results for perfect matchings. Each edge has a rank, and edges of each rank form a perfect matching. Men prefer smaller ranks and women prefer larger ranks.

| Lean theorem in namespace `StableCuts` | Result |
| --- | --- |
| `stable_iff_cuts` | In a finite profile, a matching is stable exactly when, for every rank i, the rank-i edges pair the men assigned ranks greater than i with precisely the women assigned ranks greater than i. |
| `adjacent_invariance` | Following a rank-i edge and then a rank-(i+1) edge in reverse preserves membership in the men's strict upper cut at i. |
| `stable_of_adjacent_ranks` | Any perfect matching whose assigned ranks lie in two consecutive levels is stable. |
| `offset_cut_translation` | For translation profiles over a finite abelian group, the upper cut at i is invariant under translation by the difference of the two consecutive offsets. In characteristic two this is their sum. |

## Reproduce the check

Use Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From a Lake project with these dependencies installed, run the following command, adjusting the path to the downloaded file:

```sh
lake env lean path/to/StableCuts.lean
```

The file prints the axioms of all four results. The adjacent-ranks theorem uses `propext` and `Quot.sound`. The other three also use `Classical.choice`. These lemmas concern stability of individual matchings; the unrestricted Irving–Leather upper bound remains open.
