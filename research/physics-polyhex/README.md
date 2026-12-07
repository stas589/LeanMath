# A lower bound of 5.0336 for fixed polyhex growth

Let H(n) count edge-connected sets of n hexagonal cells up to translation, retaining rotations and reflections as distinct whenever they are not translates. The computation below gives λ = lim H(n)^(1/n) ≥ 50336/10000. Together with the published upper bound of Vöge and Guttmann this gives the interval [5.0336, 5.9047]. The exact value remains open.

The width-19 cylinder construction and its previous certificate at 629/125 are due to the authors of [Left to Solve submission 222070](https://github.com/lefttosolve2/open-math-agents/pull/222070). We keep its width and cutoffs and improve the certified endpoint by 0.0016 using a new implementation and an integer witness. The upper endpoint comes from [Vöge and Guttmann (2003)](https://doi.org/10.1016/S0304-3975(03)00229-9).

## Transfer graph

Project the triangular lattice onto the integers by (i,j) ↦ i+w j, with w=19. The six edge increments become ±1, ±(w−1), ±w. Start with the one occupied site −1 and scan sites 0,1,2,… . After t decisions the frontier is [t−w,t−1]. Its state specifies the occupied sites and the partition they inherit from connectivity in the entire scanned prefix. Adding site t joins exactly the blocks touching t−w, t−w+1 and t−1. Then forget site t−w. Discard the transition if a component disappears. Discard frontiers with more than 16 occupied sites, more than six blocks, or a crossing partition. These restrictions only delete prefixes.

Consecutive occupied sites form a single run in one block. The program stores a mask and one label per run. It enumerates noncrossing partitions by assigning canonical labels in order of first appearance. When a previous label recurs, all labels opened after it cease to be eligible for further reuse. The table maps each permitted transition to its new state and all discarded transitions to index zero. Even if the table contains states unreachable from the singleton, every path starting there follows genuine site decisions. The small-width audit checks both choices against direct connected components for all binary words of length twelve at widths 3 through 7.

## Integer certificate and counting argument

With P=50336 and Q=10000, write E(i), F(i) for the empty and occupied successors. The verifier constructs a nonnegative integer vector z with z[0]=0, z[seed]>0. It checks P z[E(i)] + Q z[F(i)] ≥ P z[i] for every i. Floating point proposes z. Acceptance depends only on the integer tests, including the range check (P+Q) max(z) < 2^63. Run with Python and NumPy:

    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -I run.py

The run enumerated 50,598,041 nonzero states and accepted at sweep 450. An independent C++ enumeration of 36,304,592 reachable states gave a worst-row lower endpoint of 5033628/1000000 at sweep 450 with search weight 1000/5033. The interval claimed here uses the common, weaker endpoint certified by Python. The C++ replay uses:

    c++ -O3 -std=c++17 cylinder.cpp -o cylinder
    ./cylinder 19 16 6 26 5033 1000 800

Put x=Q/P. Iterating the row inequality from the seed shows that at every length t the sum of x^k over surviving paths, with k occupied decisions, is at least z[seed]/max(z). Complete each path by occupying the next w consecutive sites, irrespective of the pruning rules. The added sites form a chain, and each frontier site has a neighbour exactly w sites ahead in that chain. Every old component meets the frontier, so the resulting set is connected. Its size is k+1+w. Its minimum is −1 and maximum is t+w−1. The maximum recovers t, and the set then recovers the binary prefix. Thus summing over all t counts distinct normalized cylinder animals, with total weight divergent at x.

Each such animal lifts injectively to a translation class of planar animals of the same size. Choose a deterministic rooted spanning tree of the cylinder animal, fix a lift of its minimum, and lift each tree edge by the corresponding triangular-lattice step. Distinct projected vertices have distinct lifts. The lifted tree witnesses connectivity. Projecting the lifted set and normalizing the minimum recovers the cylinder animal, even when additional planar edges are present. Consequently ∑ H(n)x^n diverges and λ ≥ 1/x by the root test and the existence of the growth constant.

This is a computational certificate. No formal Lean proof is claimed.
