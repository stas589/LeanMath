# Enumerating the exceptions near rational slopes

For a fixed reduced 0<u≤v put w=u+v and α=w/(4v). On primes p≡1 modulo 24 in [X,2X], apart from O_{u,v}(X/(log X)²) primes, the strip

    |x−αp| ≤ p/(log p)^260

contains only the finite affine families of rational-gaps.md. In particular its relative density of primes with any strict triple tends to the density of an explicit finite union of reduced residue classes. For α=7/20 it is 1/4; for α=2/7 it is 1/2; for α=1/3, 3/8 and 1/2 it is zero. At α=1/2 the assertion includes all first denominators above p/2−p/(log p)^260, since x<p/2 always. This is a counting statement, in contrast to the narrower deterministic square-root gap that holds prime by prime.

## Exact test for attaining the one-third boundary

At a hard prime p, equality 11p=180i²−68i+3 with i=3x−p occurs for a strict triple if and only if 495p+154 is a square whose nonnegative square root is congruent to 17 or −17 modulo 90. Choose its unique sign m≡−17 modulo 90 and put

    i=(m+17)/90,     x=(p+i)/3,     y=p+1−3i,     z=p(15p+1)/4.

This is the unique triple attaining equality for that p. Completing the square gives m²=495p+154; the two signs cannot both be −17 modulo 90. The equality forces i≡2 modulo 3 and i≠0. It also gives 11p≥112|i|+3 because i²≥|i|. Hence x,y are positive, x<y<z, and z is integral. Substitution gives 4xyz=p(xy+xz+yz); the polynomial identity is checked in TangentEnumeration.lean. Conversely equality in the previously proved bound requires r=15 and t=1, so y and z are forced by x (the definitions there give t=9x+y−4p and 4z=p(pr+1)).

Through one million the five primes attaining equality are 3121, 104233, 228577, 374041 and 771889. Six other hard primes give squares with incompatible root classes. For instance 495·2593+154=1133² but 1133≡53 modulo 90. Thus a square-only test would report a false positive.

## Recovering an unaligned triple from few integer parameters

Write k=4vx−wp and l=4uy−wp. In the one-multiple branch use the primitive normalization x=gac, y=gbc, z=pgab from large-gcd.md. Define the signed determinant Δ=va−ub, the positive integer r=(a+b)/c and L=vk+ul. The identities of rational-gaps.md give

    vx−uy=gcΔ,     rL=w²+4gΔ²,     pL+kl=4uvgc².

They remain valid for u=v=1. For Δ≠0 one may enumerate positive integers g,c,e with e=|Δ|, the two signs of Δ and each positive divisor r of w²+4ge². Each entry determines at most one triple, because

    wa=urc+Δ,     wb=vrc−Δ,     pr=4gab−1.

Keep integral positive coordinates, a<b, the primitive coprimality conditions, a hard prime p in the desired range, and x<y<z. Conversely these tests reconstruct a strict triple by the normalized equation. The linear recovery identities are checked in Lean. In particular, gc|Δ|=|vx−uy| can be used as an exact enumeration cutoff without scanning p or x.

For p≥X and |k|≤K≤X/2, the bound in rational-gaps.md gives |l|≤32v³/u²+(2v/u)K for either type. Its proof uses y<2px/(4x−p), F=4xy−p(x+y)≤4v²p/u² and (up+k)l=4uvF−vkp; it also applies at u=v=1. Thus gc|Δ|=|k−l|/4≤C_{u,v}(K+1). For two multiples y=pA, so l=p(4uA−w); if K≤c_{u,v}X for a sufficiently small fixed constant and X is large, this forces l=0. These are exactly the direct affine rows. In the inverse branch Δ=0 is exactly the affine row a=u,b=v, which cannot occur for u=v=1 since a<b. The endpoint u=v=1 has no direct affine row either.

The parameters immediately give O_{u,v,ε}((1+K)^(1+ε)) unaligned triples using the elementary divisor bound on w²+4ge². At K≤C√X one gets the more explicit O_{u,v,C}(√X(log X)²): the bound on k,l and the tangent inequality give 0<L≤C' by pL=4uvgc²−kl≤uv(k−l)²/4−kl. Enumerate these finitely many L instead of r, with O(√X(log X)²) choices of g,c,e by the harmonic sum.

## An elementary logarithmic bound for the enumeration

In fact the number of unaligned triples for K≤c_{u,v}X is

    O_{u,v}((K+1)(log(2+K))^258).

Here is a proof avoiding assumptions on prime values of quadratics. Write J=C_{u,v}(K+1). Up to a constant the enumeration is bounded by

    Σ_{ge≤J} [J/(ge)] τ(w²+4ge²).

On dyadic boxes G≤g<2G and V≤e<2V put Y=max(G,V). The mean of τ(w²+4ge²) on such a box is O_w((log(2Y))^256). To see this, for sufficiently large Y the integer n=w²+4ge² is at most Y⁴. Split off primes larger than Y, of which there are at most four with multiplicity. Greedily group the remaining prime factors, with repetitions, into successive products ≤Y, starting a new group when the next factor would overflow. Adjacent groups have product >Y, so eight groups would give n>Y⁴. Submultiplicativity therefore gives

    τ(n) ≤ 16 Σ_{d|n, d≤Y} τ(d)^7.

For d≤Y, hold the shorter coordinate fixed. If g is the longer coordinate then the congruence in g has at most w² roots modulo d, since a solvable linear congruence requires gcd(4e²,d) dividing w². If e is the longer coordinate put h=gcd(4g,d); solvability requires h dividing w². Divide the congruence by h and invert 4g/h modulo d/h. The resulting quadratic congruence has right-hand side with gcd at most w²/h with its modulus. A square congruence z²≡a modulo m has at most 2^(ω(m)+1) sqrt(gcd(a,m)) roots: at each prime power first extract the valuation of a, and the remaining unit square has at most two roots at odd prime powers and four at powers of two; the zero class satisfies the same bound. Lifting back from d/h costs at most h. In either case there are O_w(τ(d)) possibilities modulo d. Each is met at most 2Y/d times in the longer coordinate.

The box mean is consequently bounded by a constant times Σ_{d≤Y} τ(d)^8/d. The Euler factor at a prime q is 1+256/q+O(q^(−2)), giving O((log(2Y))^256) by Mertens' theorem. Bounded Y is absorbed into the constant. Each box now costs O_w(J(log(2J))^256) in the weighted enumeration, and there are O((log(2J))²) boxes. This proves the claimed bound.

Taking K a suitable constant times X/(log X)^260 proves the initial exceptional estimate. For the finite affine rows, solvability and positive relative densities follow from the fixed congruences in rational-gaps.md. At 7/20 the only class is p≡17 modulo 40; at 2/7 the direct index is A=2 and h∈{1,2,4}, giving p≡5,6,3 modulo 7. At 1/3 the potential direct case A=1 would require p≡2 modulo 3; at 3/8 the inverse construction would require 8 dividing 3p+1. These computations give the stated densities. A finite list of slopes may be tested simultaneously, with the same exceptional order and a constant depending on the list.

As an independent check, factor enumeration at |vx−uy|≤30 recovered exactly the same inverse triples with nonzero determinant as full denominator enumeration over the 30 hard primes below 2000, for (u,v)=(1,3),(2,5),(1,1) (respectively 4,1,2 triples). The counting estimates are written proofs. These results restrict searches near prescribed rational slopes and do not yet provide a witness at every hard prime.
