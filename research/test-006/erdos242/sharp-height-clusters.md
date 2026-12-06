# How often the smallest largest denominator comes close to its absolute lower edge

Write Z(p) for the least largest denominator of a strict solution, with value infinity if none exists. Fix any reduced prime progression contained in p≡1 modulo 24. Put T=log X and U=log log X. Write H(x,y,z) for the number of positive integers at most x with a divisor in (y,z]. For every fixed β≥0 and c>0 the number of primes in that progression, X≤p≤2X, satisfying

    Z(p) ≤ (1/2+c T^(−β)) p^(3/2)

is comparable, with constants depending on the fixed parameters, to

    H(X,√X,√X exp(T^(−β))) / T.

In particular the count for a fixed positive width is of order X/(T^(1+δ₀) U^(3/2)), where δ₀=1−(1+log log 2)/log 2. For β≥log 4−1 it is of order X/T^(1+β). Thus the liminf of Z(p)/p^(3/2) is exactly 1/2 in *every* such progression, even with arbitrarily large fixed logarithmic rates of approach. These are sparse sets of primes.

There is also a multiplicity statement. Fix any positive integer height h. In each of finitely many prescribed bounded open intervals inside (√h/2,∞) request a positive finite number of distinct strict solutions with z/p^(3/2) in that interval, all of height h. The number of primes in the same progression in [X,2X] meeting all requests simultaneously is of order X/(T^(1+δ₀) U^(3/2)). Constants may depend on the intervals and requested multiplicities. At h=1 this permits arbitrarily many triples as close to the lower edge as any fixed tolerance specifies.

## The local divisor count used for the lower bound

Let p be in a fixed reduced class modulo K, h fixed, N=4hp+1, and m a fixed multiple of 4 coprime to N on any primes dividing m that occur in the divisor test (we use m=4L(h), L(Ds²)=Ds for squarefree D). Take p in a subinterval of [X,2X] of length Δ≥X/T^B for fixed B, and y comparable to √X. For T^(−B)≪η≪1 we count primes where N has a divisor F in (y,y exp η] congruent to −1 modulo m, and coprime to any prescribed fixed integer. Their number is at least a constant times

    (Δ/T³) Σ_{a≤w, squarefree} L(a;η)/a,     w=X^ε,
    L(a;η) = measure of the union over d|a of [log d−η,log d].

Here ε>0 is a sufficiently small fixed constant. This is a lower estimate for existence of the divisor; no primality of that divisor is required. Fixed constants in all lower cutoffs may be absorbed by enlarging B. The argument follows.

Exclude from the variable factors all primes dividing 6Khm and the prescribed fixed integer. Call their product S. Take squarefree a≤w coprime to S; removing these primes from the a sum costs only a constant since L(ab;η)≤τ(b)L(a;η) for coprime a,b. Select two primes v,t in [X^.020000,X^.020001] and [X^.085000,X^.085001] respectively. For each such choice select another prime u for which some d|a has

    y < d u v t ≤ y exp η,       d u v t ≡ −1 modulo m.

To see that the reciprocal sum of the allowed u is ≫L(a;η)/T, group divisors d by their unit class modulo m. For at least one class the union of the log intervals for u has measure ≥L(a;η)/φ(m). Its connected components have length ≥η. Throughout them u has logarithm comparable to T. In the corresponding fixed reduced class for u, the prime number theorem in fixed progressions gives reciprocal mass ≫ length/T in each component (partition longer components into log intervals of lengths between η and 2η; the classical exponential error is negligible for each). The component endpoints depend on v,t,a; this bound is uniform. Both v and t ranges have reciprocal prime sums bounded below by positive constants.

Impose a u v t | N. In addition require that N/a has no prime divisor ≤w outside S. This makes a uniquely determined by N. For each a,u,v,t use lower fundamental-lemma weights for that last condition at level w^s for a sufficiently large fixed s. Conditional on the base progression, each nonexceptional small prime l has density 1/(l−1) if l does not divide a, or 1/l if it does: in the latter case the unwanted condition is a further power. The local densities multiply by CRT. The sieve dimension is one uniformly in a, and the local product is ≫1/log w. Thus, on replacing prime counts by their main terms, the lower-bound sum per tuple is ≫Δ/(T² a u v t). The main terms here may use (π(x₂)−π(x₁))/φ(modulus), uniformly comparable to Δ/(T φ(modulus)) by the prime number theorem; the common numerator is used *before* combining signed weights.

For the total prime distribution error use J. Maynard, Primes in arithmetic progressions to large moduli III: uniform residue classes, Theorem 1.2 (arXiv:2006.08250). This is where moduli just above the square root, a fixed nonsquarefree progression modulus, and the rational residue −1/(4h) all matter. At either endpoint x of the prime interval use δ=0.0001, Q₂=x^.020002, Q₃=x^.085002 and Q₁=x^(.5+δ)/(Q₂Q₃). These satisfy the theorem: 40δ<.020002<.05−7δ and .1+12δ−.020002<.085002<.1−4δ−.6(.020002). For the sieve index l≤w^s the three factors of the modulus are

    q₁=K a l u,         q₂=v,         q₃=t.

The exponent of u is at most .395+o(1); take ε(1+s)<.00005. All factors lie within the respective Q bounds, including constants, since x is comparable to X. The reduced residue is the specified class modulo K and −(4h)⁻¹ on the rest. Its reduction modulo q₁q₂ is independent of q₃, exactly the uniformity supplied by the theorem. The signed coefficient multiplicity for each triple is bounded by a fixed divisor-function power: factor q₁/K as a l u, and count each allowed u only once per tuple, regardless of how many d work. Absolute mean errors weighted by this power still save arbitrarily many powers of T. Indeed Cauchy–Schwarz combines Maynard's unweighted arbitrary saving with the trivial individual error O(X/(q₁q₂q₃)) and the logarithmic reciprocal moments of fixed divisor-function powers. The trivial bound follows by interval counting and φ(n)≫n/log log n. Thus the whole error at either endpoint is O_A(X/T^A). It is negligible even at the smallest allowed Δ,η (use the term a=1). Each counted prime has a unique a and boundedly many choices for u,v,t, since each prime factor so chosen exceeds X^.019 and N≪X. This proves the claimed lower bound for distinct p.

By Koukoulopoulos, Divisors of shifted primes (arXiv:0905.0163), Lemma 2.10, the displayed small-factor sum is comparable to T² H(X,√X,√X exp η)/X. This lemma is about ordinary integers and applies for *every fixed* small ε; no replacement of an affine prime by a shifted prime is being assumed. A constant-factor change in η preserves comparability by covering each divisor interval by boundedly many translates of a shorter interval. Fixed-factor changes in the ambient scale and in y comparable to √X have the same normalized divisor count by the lemma with the same w (or directly by Ford's Theorem 1).

## Applying the lower estimate

At height h a factor f of N with f≡−1 modulo 4L(h), f<√N gives e=N/f, A=(f+1)/4, B=(e+1)/4 and a strict solution with z=pB. In particular

    z/p^(3/2) = h√p/f + (1+1/f)/(4√p).

For the edge take h=1 and put η=c' min(1,T^(−β)) with c'>0 sufficiently small in terms of c. Partition [X,2X] into intervals of lengths comparable to ηX with relative width at most η. At a left endpoint P choose f between 2√P exp(−3η) and 2√P exp(−2η). This is below √N and gives z/p^(3/2)≤1/2+c T^(−β) throughout the prime interval by the identity. Sum the local lower bound. The universal inequality p+6B≤4B²+1 from largest-denominator.md supplies the reverse liminf inequality.

For simultaneous intervals first choose distinct target values c_i therein, one per requested triple. Choose a large fixed real R and distinct positive integers r_i≡1 modulo 4hK with r_i/R as close to h/c_i as needed (round in the progression). Put M=lcm(r_i), and extend the p progression by M|4hp+1; this is a compatible reduced class since (M,4hK)=1. On a sufficiently short fixed-relative interval of p near X, choose F in a sufficiently narrow fixed-relative window near √X/R, F≡−1 modulo 4L(h), coprime to M. The local estimate applies with the extended progression. The factors f_i=r_i F divide N and have the correct residues. Their sizes relative to √p can be made arbitrarily close to h/c_i<2√h. Hence all give strict triples in the indicated intervals. The f_i are distinct and determine their middle denominators p(f_i+1)/4. For example, at the hard prime 35689321 the pairs (A,B)=(2729,3270),(2951,3024) both give z<0.55 p^(3/2).

## Matching upper estimates

For bounded z/p^(3/2) only boundedly many heights h occur, by 4B²>ph; the one-multiple type has z≥p(3p+1)/4. At any such height the condition forces a divisor of N in a fixed-ratio interval at scale √X. For the shrinking edge only h=1 occurs for large X; both f,e are within O(η√X) of 2√p with η=T^(−β), since e+1=4B, f e=4p+1, f<e. On prime intervals of relative width comparable to η this gives one common divisor interval with log length O(η), and lower endpoint ≤√(max N).

For clarity, Ford's short-interval upper bound for shifted primes (Koukoulopoulos, Theorem 1.3, from Ford, The distribution of integers with a divisor in a given interval, §14) applies with the same order to the fixed affine inputs N=4hp+1 in the range we need. Here are the changes in that proof. Use x comparable to 4hX for the possible N, and λ=1 in the factorization n=a l b in Ford's Lemma 14.1. In the large-z case of that lemma, which covers divisor scales comparable to √X, the discarded integers in the reduction to set A in (6.2) are bounded before imposing the primality condition. In the large sieve for b after (6.4), retain the exclusion b≡0 at small primes for roughness, and exclude a l b≡1 at sieving primes not dividing 4h. Every input under consideration passes this latter test since (n−1)/(4h) is a prime comparable to X. Dropping finitely many sieving primes enlarges the product bound by a constant depending on h; the prime 2 can be omitted from both conditions. All other root counts and all subsequent positive sums over a,l are those in Lemma 14.1 and §14. This yields the short-interval bound O_h((Δ/X) H(X,√X,√X exp(O(η)))/T), using the scale comparability above. Here β≤log 4−1 suffices: log width is above (log X)^(−1/2), and prime interval lengths ≍ηX exceed X/(log X)^10. For fixed width use the same bound on a bounded number of intervals, choosing a fixed upper window that covers all candidate smaller factors and satisfies the size hypotheses. Summing proves the upper bound in this range, including the fixed-width multiple requests (one of the bounded target intervals suffices).

For β≥log 4−1 the upper estimate follows even from Brun–Titchmarsh. For each integer f comparable to √X, f|4p+1 puts p in one reduced residue modulo f, and closeness to 2√p restricts p to an interval of length O(ηX). Thus the total is O(ηX/T) since Σ_{f≍√X}1/φ(f)≪1 and log(ηX/f)≍T. Ford's ordinary-divisor formula gives H≍ηX here. For fixed width it gives H≍X/(T^δ₀ U^(3/2)). These estimates count primes with a solution; the general conjecture remains open.

The analytic proof uses the primary theorems cited above. HeightClusters.lean verifies the factor extension and both triples at the sample prime with Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
