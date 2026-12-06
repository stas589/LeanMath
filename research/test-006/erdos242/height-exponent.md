# The least largest denominator has exponent 3/2 on a density-one set of hard primes

For p ≡ 1 modulo 24 prime, let Zmin(p) be the least largest denominator in any strict solution of 4/p, assigning infinity when there is no solution. Then log Zmin(p)/log p tends to 3/2 in relative density on these primes.

More quantitatively, let T=log X and T^(1/3)≤B≤T^(2/3). Outside a set of O(X/B³) primes in [X,2X], every hard prime there has at least c B² distinct strict triples with two multiples of p and with largest denominator

    z ≤ C p^(3/2) exp(3B).

All constants here are absolute for sufficiently large X. For example B=T^(1/3) log log X makes the exceptional proportion O((log log X)^(-3)) among hard primes. The lower bound z≥p^(3/2)/2 follows from p+6b≤4b²+1 with z=pb in largest-denominator.md. Thus the leading exponent in the upper bound matches the universal lower exponent. The result gives no finite exclusion threshold for exceptions.

## The exact witness and the candidates

Choose h≥1. Put L(h)=Dc when h=Dc² with D squarefree. If f divides 4hp+1, f²<4hp+1 and f ≡ −1 modulo 4L(h), write e=(4hp+1)/f, a=(f+1)/4, b=(e+1)/4. Then h|a², 4ab=ph+a+b and the correspondence in height-factors.md gives the strict triple (ab/h,pa,pb). In particular

    4f z = p(4hp+1+f).

Different hits (h,f) give different triples: f=4y/p−1 and h=(y/p)(z/p)/x are determined by the ordered triple.

Set H=exp(B/10), y₀=exp(2B), V=√X exp(−2B), W=√X exp(−B). Take squarefree D and arbitrary c in [H^(1/8),H^(1/4)], with h=Dc² and m=4Dc. These heights are distinct, h≤H and m≤4H^(1/2). Let Sₕ consist of integers V<f≤W congruent to −1 modulo m whose prime factors all exceed y₀. We use both prime and composite f. Any hit f|4hp+1 has f²<X, and its largest denominator satisfies the claimed upper bound.

For an integer n define N(n)=Σₕ Σ_{f∈Sₕ} 1_{f|4hn+1}, and let λ=Σₕ Σ_{f∈Sₕ} 1/f. We have

    λ ≍ B².

Here are the sieve details. In a dyadic interval of scale v lying inside [V,W], there are ≍v/(φ(m)log y₀) such f for each h. Sieve the progression −1 modulo m by the primes up to y₀ not dividing m. Each such prime forbids one residue; the Mertens product is ≍m/(φ(m)log y₀), since all primes of m are below y₀. The original progression has length ≍v/m, and error O(1) at each squarefree sieving divisor. The dimension-one fundamental lemma of the sieve gives upper and lower bounds with absolute constants, for example at level v^(1/3), because log v/log y₀ tends uniformly to infinity; the remainder is negligible even with fixed divisor-function weights. The sieve dimension bound is uniform upon removing primes of m. Summing reciprocals over ≍B dyadic intervals gives ≍1/φ(m) per height. Finally Σₕ1/φ(m) ≍ (log H)². For the lower bound use 1/(4Dc) and positive density of squarefree D. For the upper use φ(Dc)≥φ(D)φ(c) and Σ_{j≤H}1/φ(j)≪log H.

We will also use an upper bound on shorter residual factors. In any dyadic interval [v,2v] with v≥y₀/2, in any reduced class modulo m, the number of y₀-rough integers is O(v/(φ(m)log y₀)). For example, sieve only up to y₀^(1/100) at level v^(1/3), using the upper-bound sieve. Here m≤4 exp(B/20), so the remainder is small compared with the main bound. Omitting prime factors of m larger than the sieving cutoff can only reduce the Mertens upper bound m/(φ(m)log(y₀^(1/100))).

## Variance over integers

Consider first the main densities from uniform residue classes, before endpoint errors. Each event f|4hn+1 has density 1/f. Two events with coprime moduli are independent. If the moduli share a prime q and the two heights are distinct, the events are incompatible: simultaneous divisibility forces the heights equal modulo q, yet q>y₀>H. Thus different heights contribute no positive covariance.

For the same h the joint density at f,f' is gcd(f,f')/(ff'). After counting diagonal variances by λ, the total possible extra contribution is

    O( (T/B) Σₕ 1/φ(m)² ) = o(1).

Indeed expand gcd(f,f')=Σ_{g|f,f'} φ(g). For distinct f,f' in one candidate set neither can divide the other, since a nontrivial rough quotient exceeds y₀>W/V. Thus both residual factors f/g and f'/g are larger than y₀. They belong to the same reduced class −1/g modulo m and range over an interval with endpoint ratio W/V. Their reciprocal sum is O(1/φ(m)) by the residual-factor upper sieve and O(1+B) dyadic intervals. For each h the ordered off-diagonal contribution is at most O(1/φ(m)²) times Σ_g 1/g over rough g≤W. The latter is O(T/B) by the Euler product over y₀<q≤W. Finally Σₕ1/φ(m)² ≪ (log log X)² H^(−1/4) by φ(m)≫m/log log X and the lower cutoffs on D,c. This proves the claimed variance bound λ+o(1).

## Restricting to primes without losing a full logarithm

Use a nonnegative Selberg weight w(n)=(Σ_{d|n, d≤H} t_d)² with t₁=1, |t_d|≤1 and

    Q = Σ_{d,e≤H} t_d t_e / lcm(d,e) ≪ 1/log H.

These are the elementary upper-bound sieve weights for the zero residue at primes up to H; the minimizing quadratic form is the reciprocal of Σ_{d≤H} μ²(d)/φ(d), which is ≫log H before taking the reciprocal. Every prime p in the interval has w(p)=1.

Expand the weighted sum of (N(n)−λ)² over integers X≤n≤2X. Each lcm(d,e) from the weight is coprime to every candidate modulus. Hence the main term of every congruence count acquires exactly the common factor XQ, and the total main term is at most XQ(λ+o(1)). For each compatible single or double event and each (d,e), the Chinese remainder theorem leaves one residue class, with endpoint error O(1). Incompatible events have zero count. There are at most HW candidates, so the total absolute endpoint error is

    O(H²(HW+λ+1)²) ≪ X exp(−B).

This also justifies using signed weight coefficients in the expansion: the entire main density factors before the covariance bound is invoked. We conclude that the sum over primes with N(p)<λ/2 is bounded in cardinality by O(X/(Bλ))=O(X/B³). Each remaining hard prime gives the stated multiplicity and height. The analytic tools used here are the classical fundamental lemma in dimension one, Mertens' product and Selberg's upper-bound weights; see Friedlander and Iwaniec, Opera de Cribro. No distribution theorem for primes in moduli of size √X is used.

HeightExponent.lean checks the factor construction and exact largest-denominator identity, the large-common-factor disjointness and the diagonal variance bound. The sieve and density assertions are written proofs. Independent enumeration in height_exponent.py matched all 439 two-multiple triples with h≤40 across the 76 hard primes through 5000. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. No priority claim is made.
