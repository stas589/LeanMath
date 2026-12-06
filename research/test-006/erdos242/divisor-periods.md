# Finite quotient certificates for failure at a fixed shift

Let p be prime, 2<s<p, s≡3 (mod 4), and 4x=p+s. Write G=(ℤ/sℤ)×. Every divisor of x gives a unit modulo s. The following criterion applies to composite as well as prime shifts.

The first denominator x fails if and only if there is a subgroup H of G of index j with the following properties. Take the prime factors of x with multiplicity, project them to G/H and discard identities. Let m be the number left and let B be the set of all subset products of that list, including 1. Bars denote images in G/H.

1. 2(m+1)≤j.
2. B and the translate of B by the image of −1 are disjoint.
3. No product of two elements of B equals the image of −1/4.

Thus for each fixed s, all failures are a finite union of explicit conditions on prime factors. A certificate allows unrestricted factors in H and specifies the entire bounded multiset of factors outside H up to their cosets. For a test with no precomputed tables, H can be taken to be the stabilizer of the actual set of divisor residues. The equivalence for the Erdős–Straus equation is theorem fixed_failure in DivisorPeriods.lean.

## Why the number of factors is bounded

Let S be the residues of the divisors of x. The divisor criterion gives success exactly when a,b in S have a+b=0 or ab=−1/4 modulo s. In the quotient by H={g:gS=S}, S is the full inverse image of its projection B. Consequently either witness in the quotient lifts: for a prescribed product, lift the first factor and choose the second as the target divided by that lift. The stabilizer of B is trivial.

Appending g to a list of factors enlarges its subset-product set U to U∪gU. If a nonidentity factor of the quotient ever leaves U unchanged, it stabilizes U, and by commutativity it continues to stabilize every later set. This contradicts the trivial stabilizer of B. Hence |B|≥m+1. Disjointness from the translate by −1 yields 2|B|≤j. Conversely, an obstruction in any quotient rules out a witness before projection. Multiplicities are essential to the counting argument.

## The quadratic obstruction accounts for almost all failures

Fix s and consider hard primes p≡1 (mod 24) up to X. Say p has a quadratic obstruction at s when there exists a character χ:G→{±1} with χ(−1)=−1 and χ(q)=1 for every prime q dividing x. Such a p always fails. The number of failures *without* a quadratic obstruction is

    O_s(X/(log X)^(7/4)).

In particular, under the additional restriction that −p is a square modulo s, **all** failures obey the improved upper bound. Indeed in that case χ(p)=−1 for every odd quadratic character, whereas a quadratic obstruction gives χ(p)=χ(4x)=1. The condition alone does not ensure success: at p=97, s=19, one has −97≡6² modulo 19, yet x=29 has divisor residues {1,10}; their negatives are disjoint and their products {1,5,10} omit −1/4≡14.

Here is the counting argument. Use the actual stabilizer H. At failure the image of −1 is a nontrivial involution, so the index j is even. At j=2 the length bound gives m=0, exactly a quadratic obstruction. At j=4 one has m≤1. If m=1, write B={1,g}. An element g of order 2 would stabilize B. Otherwise g generates the cyclic quotient of order 4 and its unique involution is the image of −1. The image of −1/4 is then a square, either 1 or g², and both are products from B. Thus at j=4 one must have m=0. All the remaining possible indices are at least 6.

For completeness, at fixed index j and bound m≤C, the prime count for one subgroup is

    O_s,C(X (1+log log X)^C / (log X)^(2−1/j)).

To see this, choose Y=X^ε with ε a sufficiently small fixed constant depending on C and s. Discard p≤Y. Form the squarefree product d of the primes ℓ≤Y outside H dividing x (omitting the finitely many primes dividing 2s). It has at most C factors and d≤X^(εC). In the progression p≡−s modulo d, sieve the variable (p+s)/d. For each prime ℓ≤Y not dividing 2sd, the residue p=0 modulo ℓ is excluded. If ℓ modulo s lies outside H, also exclude p=−s modulo ℓ. These are distinct classes and d is invertible modulo ℓ. The sieve dimension is 2−1/j by Mertens' theorem in fixed progressions. Removing primes of d changes the Euler product by at most a fixed factor since there are at most C of them.

More explicitly, apply the arithmetic large sieve with Q=√(X/d) to an interval of length O(X/d). With ν(ℓ) equal to the number of excluded classes, the untruncated denominator product over ℓ≤Y is of order (log X)^(2−1/j), uniformly in d. In its normalized squarefree weights, the mean logarithm of the product is at most 2 log Y+O(1). Since log Q ≥ (1−εC)log X/2, choosing ε<1/(10(C+1)) retains a fixed positive fraction of the denominator weight below Q. Summing the resulting bounds O(X/[d(log X)^(2−1/j)]) costs at most O_C((1+log log X)^C) in reciprocal d. The small omitted inputs contribute O(Y). For j=4 use C=0; for j≥6 the positive exponent gap absorbs the fixed log-log power. There are finitely many subgroups. This gives the stated exponent 7/4.

The two-sided single-shift estimate in fixed-shift-exceptions.md then gives a relative O_s((log X)^(-1/4)) bound among failures for those without any odd quadratic-character explanation. The finite quotient criterion is checked in Lean; the sieve and the index-four refinement here are written proofs. For related divisor involutions and sieve bounds see B. Dahan, arXiv:2608.24035v2. No priority claim is intended. These statements describe failure at an individual shift; they do not prove that some shift succeeds for every prime.
