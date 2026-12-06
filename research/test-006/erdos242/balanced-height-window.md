# A logarithmic window above the minimum height exponent

Fix 0≤α<log(2)−1/2 = 0.193147... and C>0. Among primes p≡1 modulo 4 in [X,2X], the number admitting a strict Erdős–Straus solution with largest denominator z≤C p^(3/2)(log p)^α is at most

    X/(log X)^(1+κ(α)−o(1)),     κ(α)=2I((1+2α)/(2 log 2)),
    I(b)=1−b+b log b.

In particular, for almost every hard prime, every strict solution exceeds that bound. Combined with height-exponent.md, this places the density-one minimum above every one of these logarithmic windows while keeping its leading exponent equal to 3/2. For bounded windows κ(0)=1−(1+log log 2)/log 2, the usual multiplication-table exponent. We prove an upper bound on the number of primes in the window and make no sharpness claim. The earlier uniform bound in largest-denominator.md used α=1/100.

## Factor pairs and the two counts

Write T=log X, U=log T, Y=exp(T/U²), and w(n)=#{primes q≤Y dividing n}. All o(1) terms are for fixed α,C. A one-multiple solution has z≥p(3p+1)/4. For a two-multiple solution use height-factors.md: y=pA, z=pB, d=4A−1, e=4B−1, de=4hp+1=N, h|A². Thus h≪T^(2α) and both factors belong to [c√X/T^α,C'√X T^α]. If h=Dc² with D squarefree, write L(h)=Dc. Then d≡e≡−1 modulo 4L(h), since L(h)|A and L(h)|h. The complementary congruence and coprimality with p are also checked in BalancedHeight.lean.

Choose a fixed 1<t<2. First count the primes for which some h≪T^(2α) has w(N)≥tU−o(U), using for definiteness the threshold tU−U/√log U. Uniformly for each h their number is at most (X/T) T^(−I(t)+o(1)). Indeed sum the binomial moment of order j=floor((t−1)U) and divide by the binomial coefficient at the threshold. Products of j primes up to Y are X^o(1); each admissible product imposes one reduced prime progression, so Brun–Titchmarsh applies. The numerator is at most O(X/T)(Σ_{q≤Y}1/(q−1))^j/j!, and the sum is U+o(U). Stirling gives the exponent. Likewise the number of primes for which N is divisible by q² for at least U/√log U distinct q≤Y is (X/T) T^(−ω(1)) per h. Use half that threshold as moment order with squared moduli and the bounded sum Σ1/φ(q²); the resulting saving in the exponential is of order U√log U. Every pair with w(d)+w(e)>tU belongs to one of these two exceptional sets because w(d)+w(e)=w(N)+w(gcd(d,e)). Summing over h costs O(T^(2α)).

It remains to count pairs with w(d)+w(e)≤tU, weighting both factors. Put b=t/2. Their indicator is bounded by b^(w(d)+w(e)−tU). We show that the sum of b^(w(d)+w(e)) over all candidate pairs with p prime, for each fixed h, is

    ≪ X/(T L(h)) · T^(−2(1−b)+o(1)).

Split the d range into O(1+U) dyadic intervals [V,2V]. For each d coprime to 4h, let e=e₀+4hk, where e₀ is the inverse of d modulo 4h. Then p=(de−1)/(4h) is an integral affine function of k of slope d; the condition X≤p≤2X gives a k interval of length X/d. At primes q≤Y not dividing 2dh there is one excluded root for primality and another disjoint root for q|e, penalized by weight b. Ignore all q|2dh, which only increases the bound. Inclusion-exclusion up to even order R≈C₀U gives the upper estimate

    ≪ (X/d) T^(−1−(1−b)+o(1)).

Here one may mark the factor root independently with probability 1−b and always remove the prime root. The expected local product is ∏(1−(2−b)/q). Omitting the divisors of 2dh costs T^o(1): their reciprocal sum is O(log U), for example by separating primes at T². Mertens gives Σ_{q≤Y}1/q=U+o(U). The main-term truncation error relative to interval length is at most (2Σ1/q)^(R+1)/(R+1)!, below T^(−4) for a sufficiently large C₀. The interval-count rounding errors sum to at most (1+2Y)^(R+1)=X^o(1), negligible since X/d=X^(1/2+o(1)). This argument is uniform in d,h.

For the d sum retain its progression d≡−1 modulo 4L(h). The identical one-root calculation with marking probability 1−b gives Σ b^w(d)≪ (V/L(h)) T^(−(1−b)+o(1)) on the dyadic interval; omit primes dividing the modulus. Its length in the progression is X^(1/2+o(1)). Multiplying the two bounds and summing intervals proves the weighted estimate. Finally

    Σ_{h≤H} 1/L(h) ≤ Σ_{Dc²≤H} 1/(Dc) ≪ (1+log H)².

After multiplying by b^(−tU), the low-weight pairs cost (X/T) T^(−2I(t/2)+o(1)), already summed over heights. Retaining the height congruence in this step is necessary to avoid a power loss. The high-weight cost was (X/T) T^(−I(t)+2α+o(1)). Since I(t)−2I(t/2)=t log 2−1, set t=(1+2α)/log 2. This belongs to (1,2) and gives the result.

The prime counts are written arguments using Brun–Titchmarsh and Mertens. The algebraic lemmas were checked with Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The method is related to Kevin Ford, The distribution of integers with a divisor in a given interval (Ann. of Math., 2008). No uniform theorem on translated primes in short divisor intervals is assumed. The estimate concerns the size of existing solutions and leaves universal existence open.
