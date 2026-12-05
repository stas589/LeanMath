# Stable matchings of flag-ordered XOR preference profiles

Research note, 5 December 2026. A restricted result related to the Irving–Leather maximum problem. General maximality and priority of this observation are open in this note.

## Statement

Let both sides of a marriage instance be indexed by V = F₂ᵏ, k ≥ 1, n = 2ᵏ. Every man x ranks women y by the position of x+y in a common list D of all elements of V (earlier is better). Every woman uses the reverse list (later is better). In particular all lists are strict and complete.

Fix a complete linear flag 0 = H₀ < H₁ < … < Hₖ = V, dim Hⱼ = j. Call D compatible with the flag if each coset of each Hⱼ occurs as a contiguous interval. Such lists are obtained by independently choosing which child coset comes first at each internal node of the binary coset tree.

**Theorem.** For any two lists compatible with complete flags in V, their stable matchings, ordered by men's weak preference, form isomorphic partially ordered sets. In fact there is an isomorphism preserving levels between the layered graphs defined below. In particular every compatible list gives the same count as the natural binary order.

## From matchings to a layered graph

Write D = (d₀,…,dₙ₋₁). The index of a matched participant is the position of the offset of their partner. Let Aᵢ and Bᵢ be the sets of men and women with index greater than i. Put A₋₁=B₋₁=V, Aₙ₋₁=Bₙ₋₁=∅. Partners have equal indices, so |Aᵢ|=|Bᵢ|. If x is in Aᵢ, then y=x+dᵢ must belong to Bᵢ: an index below i for y would create a blocking pair, and an index equal to i would match her to x. Thus Bᵢ=Aᵢ+dᵢ. Translation by dᵢ also pairs precisely the participants of index i, giving Bᵢ₋₁=Aᵢ₋₁+dᵢ. Consequently Aᵢ is invariant under translation by vᵢ=dᵢ+dᵢ₊₁, for 0≤i<n−1.

Conversely, take any nested chain A₋₁⊇A₀⊇…⊇Aₙ₋₁ with these endpoints and invariances. Set Bᵢ=Aᵢ+dᵢ for i≥0. Translation by dᵢ sends the layer Aᵢ₋₁∖Aᵢ bijectively to Bᵢ₋₁∖Bᵢ. The resulting perfect matching is stable: if x prefers x+dᵢ to his assignment then x∈Aᵢ, and x+dᵢ∈Bᵢ prefers her assignment. These maps are inverse. Chain inclusion coordinate by coordinate compares men's assigned indices coordinate by coordinate.

Define L(D) to have layers i=0,…,n−2. Its vertices at layer i are the two-element orbits of vᵢ on V. Join vertices on consecutive layers exactly when their orbits intersect, orienting edges from the smaller to the larger layer index. A chain above is exactly a choice of vertices closed under taking predecessors. The sets Aᵢ are recovered by taking unions at each layer. Thus an isomorphism of layered graphs gives an order isomorphism of stable matchings, with the same choice of order convention on both sides.

## The lifting step

First suppose a list consists of adjacent pairs that are cosets of H={0,e}. Collapse each pair to its coset to obtain a list Q of V/H. For n≥4, L(D) can be reconstructed up to layered isomorphism solely from L(Q):

1. Place two copies of each vertex of quotient layer j at full layer 2j+1.
2. Place one vertex for each quotient edge between layers j−1 and j at full layer 2j. Join it to both copies of each endpoint of that edge.
3. At each end, add two separate boundary vertices per vertex of the nearest quotient layer. Join each boundary vertex to both copies of its quotient vertex. For a one-layer quotient perform both boundary operations separately.

Indeed at even full layers the direction is e, so each vertex is a single point z of V/H. At internal even layers it lies in one orbit of each of the neighboring quotient directions. These two directions differ: equality would identify the first and third elements of a consecutive triple in Q. Two orbits from these layers therefore intersect in at most one point. Hence quotient edges index **exactly** the internal even-layer vertices. At a boundary each orbit contains exactly two possible points. Finally an odd full-layer direction projects to the corresponding nonzero quotient direction. Over each two-point quotient orbit there are four points, paired into two full orbits. Both meet exactly the even vertices represented by its two quotient points on either side. This gives every edge in the construction.

For a flag-compatible list the quotient list is again compatible, now with the induced flag in V/H. All dimension-one instances have a single graph vertex. Iterating the lifting step proves the theorem, even if the two original flags differ.

## Counting and the eight-person case

A fixed flag has exactly 2^(n−1) compatible orders, by independent choices at the n−1 internal nodes. The order determines its flag: its first 2ʲ entries form a coset of Hⱼ, and translation by its first entry recovers Hⱼ. The number of flags is ∏(2ʲ−1), j=1,…,k, since the first line has 2ᵏ−1 choices followed by a flag in the quotient. Consequently

    2^(n−1) · ∏_{j=1}^k (2^j−1)

distinct labeled reverse-order profiles attain the natural-order count. For n=16 this gives 10,321,920 profiles, each with 195,472 stable matchings.

For n=8 this gives 128·21=2,688 profiles, each attaining 268. Separately, exhaustive enumeration in classify.cpp allows *independent* men's and women's common offset orders. Across (8!)² labeled pairs it finds maximum 268, attained 2,688 times. Inclusion and equality of these finite cardinalities give a characterization: within this two-order XOR model, the maximizing profiles are exactly the flag-compatible lists paired with their reversals. The necessity statement here uses computation at n=8. The general theorem above does not.

## Reproduction and scope

With ordinary Python 3, run:

    python3 verify_dyadic.py

The checker constructs a vertex bijection recursively and then tests bijectivity and every adjacent-layer incidence and nonincidence directly. It exhausts the fixed standard flag orders for n=2,4,8 and checks 12 deterministic sample orders each at n=16,32,64. For the independent n=8 enumeration run:

    c++ -std=c++17 -O3 classify.cpp -o classify-local
    ./classify-local

The general proof is mathematical. No Lean certificate or claim of novelty is supplied. The remaining gap to the unrestricted extremal conjecture is an upper bound over arbitrary preference profiles.

- Irving and Leather, *The complexity of counting stable marriages* (1986), DOI 10.1137/0215048.
- Left to Solve, problem IrvingLeather.irving_leather_pow_two.
