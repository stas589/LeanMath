# Large common divisors in strict Erdős–Straus triples

Let p≡1 modulo 24 be prime and g=gcd(x,y,z) for a strict triple. The complete list with g>p/8 is given by the following table. Take every indicated positive divisor q, set b=N/q, and return (gac,gbc,pgab). Every row gives increasing denominators and the displayed g is their exact gcd.

| N | q | a | c | g |
|---|---|---:|---:|---|
| p+1 | q≡3 mod 4 | 1 | 1 | (p+q)/4 |
| p+2 | q≡7 mod 8 | 1 | 2 | (p+q)/8 |
| 2p+1 | q≡7 mod 8 | 2 | 1 | (p+q)/8 |

There are no solutions in the gap (7p+1)/40 < g ≤ p/4. The maximum possible g at any hard prime satisfies 56g≤15p+1, with equality attainable exactly when p≡−1 modulo 7. A solution with g>p/4 exists exactly when p+1 has a prime divisor r≡3 modulo 4. In that case the maximum is

    (p+(p+1)/(2r))/4,

where r is the least such prime divisor. At p=577 there is no such r and the upper edge (7p+1)/40 of the lower band is attained, at (202,505,582770). At p=1009 the maximum is 86, below p/8.

## Exact normalization and derivation

Use the square-class parametrization in square-classes.md. Divide the three auxiliary coordinates by their common gcd h, replacing D by g=Dh². After relabeling, the two types have the following forms with a<b:

- Direct (two p-multiples): (gab,pgac,pgbc), with 4gabc=pc+a+b.
- Inverse (one p-multiple): (gac,gbc,pgab), with 4gabc=p(a+b)+c.

In either case a,b,c are pairwise coprime. A common prime dividing two coordinates divides the third by the equation modulo that prime, since the nonzero coefficients are 1 or p and none of the coordinates is divisible by p. For the latter point, in the direct case ab divides x<p/2 and c divides a+b≤ab+1<p. In the inverse case ac divides x, and b divides the p-free denominator y. Thus a common prime would contradict division by h. The displayed triples now show that g is their exact gcd. Conversely, in the ranges below the equations and pairwise coprimality reconstruct triples with this exact gcd by clearing denominators and checking the indicated order.

If g>p/8 then x<p/2 gives x/g≤3. In the direct case ab≤3 gives (a,b)=(1,2) or (1,3). The shift t=4gab−p is 3 modulo 4 and divides a+b. Only (1,2), t=3 survives this divisibility, contradicting p≡1 modulo 8. In the inverse case ac≤3. At ac=3 the identity and 8g>p imply pb<2pa+2c, hence b≤2a as p>6. For (a,c)=(1,3) only b=2 remains, giving 8g=p+1. For (a,c)=(3,1) the choices b=4,5,6 would give 4gab=p(a+b)+1, impossible respectively modulo 3, 4 and 4. The direct exclusion and the three remaining inverse axes are verified in LargeGCD.lean.

In the inverse branch write q=4gac−p. Then bq=pa+c. At ac=1,2 this gives exactly the rows above. Conversely each row has b>a, pa>c, and pairwise coprime a,b,c; in the two rows of modulus 8, b≡5 modulo 8. In the first row b is even and p∤b. Substitution gives the stated strict triple and exact gcd. The rows are disjoint by their normalized coordinates.

In the two lower rows b≥5 implies q≤(2p+1)/5, whence g≤(7p+1)/40. In the first row write p+1=2m, m≡1 modulo 4. A divisor q≡3 modulo 4 of m has complementary divisor m/q≡3 modulo 4. The smallest possible complementary divisor is the least prime r≡3 modulo 4 dividing m. Thus the largest q is m/r. Because 3 does not divide p+1, one has r≥7; this gives the bound and its equality criterion. At p=97 the top bound is attained by (26,364,35308).

## A finite procedure at any fixed relative threshold

Fix H≥1 and p>2H². To list all triples with g>p/(4H), the direct case needs only coprime a<b with ab≤H and divisors c of a+b. Test g=(p+(a+b)/c)/(4ab) for integrality, pairwise coprimality of the coordinates and ordering. Indeed x/g=ab<2H; when ab>H the threshold would give p(ab−H)<H(a+b)/c≤2H².

For the inverse case use all ordered pairs (a,c) with ac≤H; for each divisor q of pa+c congruent to −p modulo 4ac, put b=(pa+c)/q and g=(p+q)/(4ac). Test a<b, pa>c and pairwise coprimality. These are the only unbounded divisor searches needed. For the finite additional list take H<ac<2H and a<b satisfying b(ac−H)≤Ha. Test g=(p(a+b)+c)/(4abc) for integrality and the same order and coprimality conditions. This exhausts the case since 4Hg>p is equivalent to p[b(ac−H)−Ha]<Hc, and 0<Hc<2H²<p. The finite additional list depends only on H.

## Many distinct large gcds on almost all hard primes

For each fixed 0<α<1, put T=log X and U=log log X. Apart from O_α(X exp(−c_α U³)) primes p in [X,2X], every hard prime has at least c_α U³ distinct exact gcd values exceeding p/(4T^α). Here and below c_α denotes positive constants that may be decreased. These are inverse triples.

Set H=floor(T^α), Z=exp(T^(1/4)), Y=exp(T^(1/2)). Work in a reduced class h modulo L=lcm(24,4,8,...,4H) compatible with p≡1 modulo 24. Its logarithm is O(H log H)=o(T). For each coprime (a,c) with ac≤H retain primes Z<q≤Y with q≡−h modulo 4ac, assigning the root p≡−c/a modulo q. The assigned roots for a given q are distinct: different reduced fractions c/a have cross-products at most H²<q. A hit gives b=(pa+c)/q>a and g=(p+q)/(4ac). Since gcd(a,c)=1, and p and q are prime to ac, the equation for b implies gcd(b,a)=gcd(b,c)=1. Thus this g is exact. Different hit primes give different gcds: cross multiplication gives p(ac−a'c')=a'c'q−acq', whose right side has absolute value at most HY<p. Consequently ac=a'c' and q=q' by the equality of the two fractions.

For each q let ω(q) count the assigned roots, and let λ=Σ ω(q)/q. Uniform Siegel–Walfisz in moduli 4ac≤4H, all bounded by a fixed power of log Z, gives by partial summation

    λ = (U/4) Σ_{ac≤H, gcd(a,c)=1} 1/φ(4ac) + o(1).

The accumulated error is o(1) even after O(H log H) progressions, by taking a sufficiently large fixed logarithmic saving. The sum is bounded below by a constant times (log H)². Indeed restrict a,c≤sqrt(H) and use weight 1/(4ac). The fraction of harmonic weight lost to pairs sharing a prime is at most Σ_{n≥2}1/n²<1, by the union bound. Hence λ≥c_α U³ uniformly in h.

Truncate the q list in increasing order once its weight first reaches a fixed sufficiently small c_α U³; the overshoot is at most one. For integers in the class let W count hits. Bound 2^(−W) by its even Bonferroni expansion through R terms, with R an even integer just above 20U³, as in square-classes.md. The arithmetic progression intersection counts have total rounding error at most L(1+2H²Y)^(R+1)=exp(o(T)) after summing over classes. The normalized independent main term is bounded by exp(−λ/2)+(λ/2)^(R+1)/(R+1)!. Multiplying by 2^(λ/4) bounds exceptions to W≥λ/4 and gives the claimed exponential saving. The prime count is bounded by the count of integers so obtained. The estimate gives no solution for an arbitrary exceptional prime.

A separate full enumeration of strict triples for all 38 hard primes below 2500 agreed with the table as a multiset of (g,x,y,z), including the exact maxima when the first row is present. Fourteen primes hit the first row, 21 hit lower rows only and three missed all three. The general threshold procedure also matched full triple enumeration in all 151 tests with p<1000, H≤12 and 2H²<p. The sieve, the normalization, the maximum and the general threshold procedure are written proofs. No mathematical priority claim is intended.
