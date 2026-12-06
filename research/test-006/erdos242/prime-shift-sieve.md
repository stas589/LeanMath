# Prime shifts close to the smallest possible first denominator

Fix positive integers a and H, real numbers 0 < θ < γ < 1 and A > 0. For X sufficiently large, all but O(X/(log X)^A) primes p in [X,2X] congruent to 1 modulo 24 admit at least H strict solutions

    4/p = 1/x + 1/y + 1/z,     0 < x < y < z,

with distinct prime shifts q = 4x − p satisfying

    exp((log X)^θ) < q ≤ exp((log X)^γ).

In each solution the first two denominators have reduced ratio x:y = a:b for some b > a, and precisely the last denominator is divisible by p. The implied constant may depend on all fixed parameters. A finite list of prescribed numerators a can be imposed on the same p by taking a union of exceptional sets. For example, for a=1 the first denominator divides the second. The theorem leaves open whether every hard prime admits any strict solution.

## Exact factorization and witnesses

For positive a,b,k,m, the direct certificate a+b=kt, p+t=4abm is equivalent to bq=kp+a, q+1=4akm for some natural q. For the inverse certificate a+b=kt, 1+pt=4abm, the corresponding conditions are bq=pa+k, q+p=4akm, provided gcd(k,p)=1. These are identities at fixed k,m; q in the inverse certificate is the first shift whenever b>a and k<pa. All three identities, including the ordered triple below, are checked in LinearDivisorCover.lean.

Choose k coprime to a. A prime q in the stated window satisfying

    q | pa+k,                 q ≡ −p (mod 4ak)

gives b=(pa+k)/q and m=(p+q)/(4ak). For fixed a,k and sufficiently large X, one has a<b and k<pa. The triple is

    x=akm,                   y=bkm,                   z=pabm.

It is strict. Indeed b>a and pa>k, and after clearing denominators the fraction identity reduces to 4akmb=p(a+b)+k, which follows from bq=pa+k. Also gcd(a,b)=1 since every common factor divides k. Here p exceeds a,k,m and p does not divide b since bq=pa+k. Finally 4x=p+q. For p=1033, a=5, k=1, q=7 one obtains b=738, m=52 and the triple (260,38376,198212040).

## Counting failures

For a fixed finite block S of distinct positive k coprime to a, let L be the least common multiple of 24 and all 4ak. Work in a reduced class r modulo L compatible with p ≡ 1 modulo 24. All primes in [X,2X] belong to reduced classes once X exceeds L.

Put Z=exp((log X)^θ) and Y=exp((log X)^γ). For each prime Z<q≤Y, let Ω(q) consist of the residue classes −k/a modulo q for k in S such that q ≡ −r modulo 4ak. Once Z exceeds L and the largest k, all these classes are distinct and a is invertible modulo q. Any integer n ≡ r modulo L hitting Ω(q) satisfies both witness conditions with p replaced by n. Write ω(q)=|Ω(q)|. The prime number theorem in each of the finitely many fixed arithmetic progressions, followed by partial summation, gives

    λ = Σ ω(q)/q = ((γ−θ) Σ_{k∈S} 1/φ(4ak) + o(1)) log log X.

Indeed the reciprocal-prime sum between Z and Y in any one such reduced progression is (log log Y − log log Z)/φ(4ak) + o(log log X).

For clarity, an elementary upper sieve suffices. Apply the even Bonferroni bound to the count of integers n in [X,2X] in class r avoiding every Ω(q), keeping intersections of up to R primes. For a set J of primes the Chinese remainder theorem gives main term (X/L) times the product of ω(q)/q, with absolute error O(product of ω(q)). Take R to be an even integer within 2 of C log log X. Summing all absolute counting errors costs at most O((1+|S|Y)^(R+1)) = X^o(1), since γ<1.

For the main terms use independent Bernoulli variables with probabilities ω(q)/q. Their even Bonferroni upper bound exceeds the probability of zero hits by at most the next elementary symmetric sum, at most λ^(R+1)/(R+1)!. The zero-hit probability is at most exp(−λ). Choose C sufficiently large, depending only on the fixed parameters and S, so that the factorial bound is O((log X)^(-A-1)). Choosing S to make (γ−θ) Σ 1/φ(4ak) > A+1 makes exp(−λ) equally small for sufficiently large X. Such a finite block exists even after excluding any finite list of k, since φ(4ak)≤4ak and the reciprocal sum of integers coprime to a diverges. Summing over the fixed classes modulo L proves the required bound for absence of a witness in S.

Choose H pairwise disjoint blocks this way. Outside the union of their exceptional sets, each gives a prime shift q. One prime q cannot serve two different k once Z exceeds all differences |k−k′|, since it would divide both pa+k and pa+k′. Thus the H first denominators are distinct, which proves the assertion.

Only the algebraic identities and construction are formalized in Lean. The distribution estimate above uses the classical prime number theorem for fixed arithmetic progressions. For background on counting type I and II solutions, see C. Elsholtz and T. Tao, “Counting the number of solutions to the Erdős–Straus equation on unit fractions”, arXiv:1107.1010. No priority claim is intended.
