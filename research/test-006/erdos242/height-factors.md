# Factorization by height and a density-one upper bound for the largest denominator

For all but O(X/(log X log log X)) primes p≡1 (mod 24) in [X,2X], there are at least c log log X distinct strict decompositions with

    z ≤ p^(7/4 + 1/log log p),

where c>0 is absolute and X is sufficiently large. The constructions have the form (x,pA,pB), A<B. This gives existence with a size restriction for a density-one subset. The argument does not provide a solution for each exceptional input.

## Exact factor search

Given such a triple, the integer h=AB/x satisfies ph+A+B=4AB, as proved in LargestDenominator.lean. Conversely, for positive A<B and h satisfying this identity, a triple with this h exists exactly when h divides A². In fact (4A−1)AB≡A² (mod h), and directly multiplying A+B≡4AB by A shows h|A² implies h|AB, while h|AB implies h|A². Put x=AB/h. The inequality ph>B implies x<pA. Clearing denominators now verifies the equation.

Write h=Dc² uniquely with D squarefree, and set L(h)=Dc. Then h|A² is equivalent to L(h)|A. Thus enumerate divisors d of 4hp+1 satisfying

    d² < 4hp+1,             d ≡ −1 (mod 4L(h)).

For e=(4hp+1)/d we automatically have e≡−1 modulo 4L(h), since L(h)|h. The indices are A=(d+1)/4 and B=(e+1)/4. This is a bijection for each h. A related previously documented square-divisor criterion is 4A−1 | p+4m with m|A²; see chasebryan/centl, “Standard Type II as the square-divisor completion of López Type A” (August 2026), and M. A. López, arXiv:2404.01508.

For hard primes the complete search has the sharp bound

    720h ≤ (p+23)².

To see this put t=4x−p. Then th=A+B and m=tA−x satisfies mh=A², 0<m<x and tA=x+m. For any b≤m with b>0 one has bt²h≤(x+b)², since m(x+b)²−b(x+m)²=(m−b)(x²−bm)≥0. If t=3 then x≡1 modulo 6 and m≡2 modulo 3. The possibility m=2 makes A odd by x+m=3A, contradicting A²=2h. Hence m≥5, and b=5 gives the bound. Otherwise t≥7; taking b=1 gives 784h≤(p+11)² since 28(x+1)≤t(p+11). Equality in the global bound is attained for every prime p=120n+97: put c=2n+2, b=6n+5, h=5c², A=5c, B=5cb and x=5b. Reconstruction, the bound and this family are formally checked in HeightFactors.lean. An independent exhaustive comparison for the 12 hard primes through 750 recovered all 65 two-multiple triples, including four bound equalities.

## Producing small largest denominators

Write T=log X and U=log log X and take h≤H=⌊T⌋. Choose a large fixed b and two bounds

    Z=X^(1/4−1/(2U)),       Y=X^(1/4)/T^b.

For each prime Z<q≤Y and each h≤H with q≡−1 modulo 4L(h), test whether q divides 4hp+1. A hit supplies the factor d=q in the exact search: q²<X≤4hp+1. The constructed largest denominator is at most O(HX²/Z), below the claimed bound for large X. Different hits for the same p give different triples: h is determined by the triple and q=4A−1 is its smaller factor.

We use the uniform distribution on hard primes in [X,2X]. For each q let R_q be the set of residues −(4h)⁻¹ modulo q for the indicated h. These residues are distinct since q>H. Define W to be the number of q for which p modulo q belongs to R_q, and set

    λ = Σ_q |R_q|/(q−1).

Uniformly for h≤H the Siegel–Walfisz theorem and partial summation give

    Σ_{Z<q≤Y, q≡−1 mod 4L(h)} 1/(q−1)
        = (log log Y − log log Z)/φ(4L(h)) + O(T^(−5)).

The moduli are at most 4T, both endpoints have logarithms comparable to T, and an arbitrarily large fixed logarithmic saving is available. The logarithmic difference is asymptotic to 2/U. Also Σ_{h≤H} 1/φ(4L(h)) ≫ (log H)²: restrict to h=Dc² with D,c≤H^(1/4) and D squarefree. These heights are distinct, and the sum dominates (1/4)(Σ_D 1/D)(Σ_c 1/c). The positive density of squarefree integers gives the bound by partial summation. Consequently λ≫U.

For completeness, the first two moments have the same main terms as for independent events of probabilities v_q=|R_q|/(q−1):

    E W = λ+O(T^(−3)),
    E[W(W−1)] = Σ_{q≠r} v_q v_r + O(T^(−3)).

For distinct q,r the simultaneous conditions pick |R_q||R_r| reduced classes modulo 24qr with p≡1 modulo 24. For a single q the modulus is 24q. Apply Bombieri–Vinogradov in its maximal residue-class form for counting primes on [X,2X]. Each double modulus occurs for at most two ordered pairs; its weight in the absolute error is at most 2H². The sum of maximal errors is O(X/T^A) for any prescribed fixed A when b is sufficiently large, since 24Y²=24√X/T^(2b). After division by the prime count, of order X/T, these errors are O(T^(−3)) on choosing, for example, A=10. Normalizing the main terms uses the prime number theorem modulo 24 with an arbitrarily large fixed logarithmic saving; the trivial bound λ≪H suffices here. The variance is therefore at most λ+o(1). Chebyshev gives P(W<λ/2)≪1/U. This proves the claimed exception count and multiplicity.

The density estimate is a written proof. Its analytic inputs are the classical Siegel–Walfisz and Bombieri–Vinogradov theorems; see K. Kedlaya, Analytic Number Theory, “The Bombieri–Vinogradov theorem: statement”. Together with largest-denominator.md this puts the minimum largest denominator between p^(3/2)(log p)^(1/100) and p^(7/4+1/log log p) on a density-one set. No optimality claim is made for those exponents.
