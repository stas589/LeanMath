# Many strict solutions at every shift in a growing initial interval

Write T=log X and U=log log X. Fix 0<δ<δ₀, where

    ρ = 1/9 + 2√3/(3π),       δ₀=(1−ρ)/2=0.26066814…

For some η=η(δ)>0, outside O_δ(X/T^(1+η)) exceptional primes in [X,2X], every prime p≡1 modulo 24 has all of the following properties simultaneously, for every s≡3 modulo 4 with 3≤s≤T^δ.

1. With first denominator x=(p+s)/4 there are at least T^(1/10) strict triples with two denominators divisible by p and at least T^(1/10) with only one.
2. With last denominator z=p(ps+1)/4 there are at least T^(1/10) strict triples with only one denominator divisible by p.

The two prescriptions refer to their respective families of solutions. In particular every first denominator from (p+3)/4 through floor((p+T^δ)/4) works, including all intervening composite shifts. One may take δ=1/4.

There is also control of a residue at the fixed first denominator. For every k≥1 with sk≤T^δ and each integer v with gcd(sv−x,sk)=1, at least T^(1/10) one-multiple triples there have z/p≡v modulo k.

## Exact counts and the divisor statement

For x=(p+s)/4 and s<p, the factorization (sy−px)(sz−px)=(px)² gives the following exact counts:

- Two multiples: half the number of d dividing x² with d≡−x modulo s.
- One multiple: the number of d dividing x² with 4d≡−1 modulo s.

Indeed in the first case the pair of factors is {pd,p x²/d}. The complementary divisors d and x²/d have the same valid residue; they are distinct since s>2 and gcd(x,s)=1. In the second case the pair is {x²/d,p²d}. The latter is larger since p>x. Its residue is −px exactly when 4d≡−1, using p≡4x modulo s. The complementary factor then also has residue −px. Thus z/p=(x+pd)/s, and distinct d give distinct triples. Both remaining denominators exceed x because s<p. These cases exhaust the possibilities by divisibility at p.

For B=(ps+1)/4, a single p-multiple at z=pB leaves sxy=B(x+y). The exact count is half the number of d dividing B² with d≡−B modulo s, by factoring (sx−B)(sy−B)=B². Again s>2 and gcd(B,s)=1 rule out equal factors. The smaller denominator is ≤2B/s<p, and the larger is ≤(B+B²)/s<pB. Reduction of the equation modulo p rules out p dividing either x or y.

We prove a stronger divisor statement. For each of n=(p+s)/4 and n=(ps+1)/4 and every multiple m of s with m≤T^δ, every unit class modulo m occurs among divisors of n² at least

    T^((log 3)/3)/(2φ(m))

times. At m=s this implies both counts above, since (log 3)/3−δ₀>0.105. At m=sk, choose d≡p⁻¹(sv−x) modulo sk. Its class is a unit and reduces to −1/4 modulo s, giving the prescribed z/p. This argument allows k and s to have common factors.

## Fourier count

Fix a small ε>0 and let Z=exp(T^ε), Y=exp(T^(1−ε)). Form Q by taking once each prime q between Z and Y dividing n, and let K be their number. Then Q² divides n² and divisors of Q² have independent exponent choices 0,1,2. For a character χ of the units modulo m put

    wχ(q)=|1+χ(q)+χ(q)²|/3,          Fχ=∏_{q|Q}wχ(q).

By character orthogonality the number of these divisors in any unit class differs from 3^K/φ(m) in absolute value by at most (3^K/φ(m)) Σ_{χ≠1} Fχ. All q exceed m. The character identity for any list of primes and the divisibility of the resulting products are formalized in ShiftSpectrum.lean. Distinctness for distinct primes follows from unique factorization.

It suffices to exclude K<U/3 and Σ_{χ≠1}Fχ>1/2 for all the indicated s,m and both choices of n.

## Uniform upper sieve

For fixed s,m and a nonprincipal χ, let h be its order. Its mean weight on the units is

    ρ_h=(1/h) Σ_{j=0}^{h−1} |1+2 cos(2πj/h)|/3.

Order 2 gives 2/3. At order h≥3 the mean square of the normalized three-term character sum is 1/3 by orthogonality, hence ρ_h≤1/√3. As h tends to infinity the Riemann sum tends to ρ above; integration of the absolute value splits at 2π/3 and 4π/3.

Uniformly for s,m≤T^δ and both choices of n we have

    Σ_{X≤p≤2X, p≡1 mod 24} Fχ
      ≪ X exp(−[(1−ε)+(1−2ε)(1−ρ_h)] U).

The same estimate holds for the sum of (1/3)^K with ρ_h replaced by 1/3. To verify it, sieve the integers in the interval. For each prime q≤Y assign factor zero on the residue p=0 modulo q. For Z<q≤Y assign the additional factor wχ(q) on the residue p=−s or p=−1/s modulo q, respectively. All other residues receive factor one. The two residues are distinct; q>s in the second test. For a hard prime p in the interval the product is the desired weight. The sum over all integers bounds the sum over those primes.

The independent product model has total local loss

    λ = Σ_{q≤Y} 1/q + Σ_{Z<q≤Y}(1−wχ(q))/q
      = [(1−ε)+(1−2ε)(1−ρ_h)] U + O(1).

Indeed use Mertens' theorem in the first sum and Siegel–Walfisz with partial summation for the second. The moduli m≤T^δ are bounded by a fixed power of log Z. The error per reduced class can be taken O(T^(−δ−2)) using a sufficiently large fixed logarithmic saving. The resulting O(1) is uniform. Constant weight is the same computation.

For the comparison take the even Bonferroni upper bound through R terms, with R an even integer just above 100U. This applies to factors in [0,1] by independently activating each local exclusion with its assigned loss probability. The Chinese remainder theorem bounds total rounding errors by (1+2Y)^(R+1)=exp(o(T)). The independent truncated main term per integer is at most exp(−λ)+λ^(R+1)/(R+1)!. Since λ≤2U+O(1), the error is O(T^(−10)). This proves the asserted estimates without requiring primes in progressions to products of the sieve primes.

## Summing over the interval of shifts

For K<U/3 the weight (1/3)^K is at least T^(−(log 3)/3). Summing over at most T^δ shifts and both n gives an exceptional count O(X/T^(1+η)) provided

    δ < 2/3 − (log 3)/3 = 0.30046…

and ε,η are sufficiently small. K depends on s and n, not on m.

For bounded orders h≤M there are at most m^o(1) such characters, with M fixed. Indeed m is a product of prime powers whose unit groups are cyclic at odd prime powers and have at most two cyclic factors at powers of 2. Thus the number of characters whose order divides lcm(1,…,M) is at most lcm(1,…,M)^(ω(m)+1), and ω(m)=O(log m/log log m). There are at most τ(m)=m^o(1) choices of s dividing m. Since ρ_h≤2/3, summing the weighted prime bounds over m≤T^δ in this range of orders costs T^(δ+o(1)) and leaves a positive power saving relative to X/T whenever δ<1/3.

For h>M choose M sufficiently large that ρ_h≤ρ+κ, with 2δ<1−ρ−κ. There are at most φ(m) characters per modulus. The total cost including shifts is T^(2δ+o(1)); the high-order bound again leaves a positive power saving relative to X/T. Markov's inequality at 1/2 converts these total weights into a count of primes where some character sum exceeds 1/2. Choosing ε and then η small enough for all three positive margins proves the theorem.

Independent enumeration for the 30 hard primes below 2000 and all 15 shifts from 3 to 59 checked each of the two first-denominator formulas and the last-denominator formula (450 prime-shift pairs). Full divisor coverage is sufficient and can fail even when both branches succeed: at p=73,s=11,x=21, the residues of divisors of x² omit 2 and 6 modulo 11, while one triple of each type exists. The growing-window estimate is a written proof. Its exceptional set does not establish a witness for every prime.
