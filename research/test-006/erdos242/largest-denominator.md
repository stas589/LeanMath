# The smallest possible largest denominator

Let p ≡ 1 (mod 4) be prime and let 4/p = 1/x + 1/y + 1/z with 0 < x < y < z. Then z=pB for a positive integer B, and

    p+6B ≤ 4B²+1.

Equality forces x=(B−1)B, y=p(B−1); conversely these denominators and z=pB solve the equation when p=4B²−6B+1 and B≥2. For hard primes p≡1 (mod 24) equality requires B≡0 (mod 12), by reduction modulo 24. It occurs, for example, at p=2161, B=24. Infinitude of prime values of this quadratic is not used. Throughout the first band 2z²≤p³, solutions correspond precisely to 0<A<B with

    p+A+B=4AB,    2B²≤p;    (x,y,z)=(AB,pA,pB).

Equivalently factor 4p+1 as (4A−1)(4B−1) with these size conditions. Elsholtz and Tao already observed p | z in “Counting the number of solutions to the Erdős–Straus equation on unit fractions”, arXiv:1107.1010. The envelope, equality case and first-band equivalence are checked in LargestDenominator.lean.

## Derivation

The first denominator satisfies x<p/2. Clearing denominators and reducing modulo p shows that p divides y or z. If only one of them equals pB and the other is v, then (4B−1)xv=pB(x+v). Since p divides neither x nor v, write 4B−1=pt, so t≡3 modulo 4. We have v(tx−B)=Bx and therefore v≤Bx<pB. Thus z=pB and 4B≥3p+1.

If both are multiples, put y=pA, z=pB. Clearing denominators yields x(4AB−A−B)=pAB, with 0<A<B. Hence 4AB−A−B=ph, xh=AB for a positive integer h. In particular

    (4A−1)(4B−1)=4hp+1,
    4B²−6B+1−p=(h−1)p+(4B−1)(B−1−A).

Both terms in the last expression are nonnegative. They vanish simultaneously exactly in the stated equality case. In the single-multiple case the envelope is strict using 4B≥3p+1 and p≥5. When 2B²≤p the single-multiple case is impossible and ph=4AB−A−B<4B²≤2p, forcing h=1. Conversely p+A+B=4AB implies B<p, and substitution verifies the strict triple.

## A density-one strengthening

For all but O(X/(log X)^(1+1/50)) primes p≡1 (mod 4) in [X,2X], **every** strict solution has

    z > p^(3/2) (log p)^(1/100).

The statement is about denominator size and does not imply existence. Here and below X is sufficiently large, and logarithms are natural. We give the counting proof; this part is not formalized.

Write T=log X and L=log log X. If the bound fails for a solution, then B≤C√X T^(1/100) for an absolute C. This excludes the single-multiple case. In the two-multiple case h≤C' T^(1/50) and N=4hp+1 has a factorization N=de with d=4A−1 and e=4B−1. Both factors lie between c√X T^(−1/100) and C''√X T^(1/100), since N≥4X. We bound the prime count for each fixed h uniformly. Put Y=exp(T/L²), and let w(n) count distinct prime factors of n up to Y.

**A factor with few small primes.** In any dyadic interval [U,2U] meeting this range, the number of integers d with w(d)≤0.7L is at most

    U exp(−(I(0.7)+o(1))L),       I(a)=a log a−a+1.

To verify this bound, sum 0.7^w(d) using an even Bonferroni truncation of the product of (1−0.3·1_{ℓ|d}) over primes ℓ≤Y. This is ordinary inclusion-exclusion after independently retaining each divisor event with probability 0.3. Use an even truncation order R=C₀L+O(1). Replacing each intersection count by U divided by its modulus costs at most (1+Y)^(R+1)=X^o(1) overall. For the main terms the independent product is at most exp(−0.3Σ1/ℓ); the error at the truncation is at most (0.3Σ1/ℓ)^(R+1)/(R+1)!. Take C₀ sufficiently large. Since Σ1/ℓ=L+o(L), Markov's inequality for 0.7^w(d) gives the displayed exponent.

For each such factor d dividing 4hp+1, the prime p is in one reduced residue class modulo d; if gcd(d,4h)>1 there are no such primes. Brun–Titchmarsh bounds their number by O(X/(φ(d)T)), uniformly since d=X^(1/2+o(1)). Using d/φ(d)≪log log d, and summing over O(1+L) dyadic intervals, we get at most (X/T)exp(−(I(0.7)+o(1))L) primes. This also counts the case in which e is the factor with few small primes.

**Two factors with many small primes.** Suppose w(d), w(e)>0.7L. Then either w(N)≥1.36L, or more than 0.04L primes ℓ≤Y divide both factors, in which case ℓ² divides N. For the first alternative put a=1.36, j=⌊(a−1)L⌋. Count j-element sets of primes dividing N. Their products are at most Y^j=X^o(1), so Brun–Titchmarsh gives the uniform bound

    O(X/T) · (Σ_{ℓ≤Y} 1/(ℓ−1))^j /
                    [⌈aL⌉(⌈aL⌉−1)···(⌈aL⌉−j+1)].

Indeed primes dividing 4h cannot occur, and each set of the remaining primes imposes one reduced class. The reciprocal sum is L+o(L). By Stirling's formula this count is at most (X/T)exp(−(I(a)+o(1))L). For the second alternative use the same moment with j=⌊0.02L⌋, threshold 0.04L, and squared moduli. The sum Σ1/φ(ℓ²) is bounded and Y^(2j)=X^o(1). The resulting count is O((X/T)exp(−cL log L)) for an absolute c>0.

Finally I(0.7)>0.050 and I(1.36)>0.058. Summing the per-h bounds over O(T^0.02) choices of h leaves a saving exceeding T^0.02 for sufficiently large X, proving the claim. This argument uses the classical Brun–Titchmarsh inequality and Mertens' estimates. The use of a balanced factorization is related to the multiplication-table problem; see K. Ford, “The distribution of integers with a divisor in a given interval”, Annals of Mathematics 168 (2008). No translated-prime result for p+λ is assumed for the varying forms 4hp+1, and no priority claim is intended.
