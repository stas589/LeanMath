# A sharp upper bound and the distribution of quartic-sized denominators

For every prime p≡1 (mod 24) and every strict triple x<y<z for 4/p,

    240z ≤ p(p+3)[p(p+3)+20].

Equality is attainable exactly when p≡97 (mod 120). A separate exact test, valid for every hard prime, describes when a solution exists with z>p⁴/600. It is the union of three conditions:

- p≡2 (mod 5);
- p≡8 (mod 11);
- p≡3 (mod 5) and p≡±1 (mod 7).

Its relative density among hard primes is 2/5. These conditions concern the existence of an unusually large last denominator. Primes outside the union may have many other solutions.

## Factor pairs for the two types

Put t=4x−p. Then 3≤t<p, t≡3 modulo 4, and with n=px,

    d=ty−n,    e=tz−n,    0<d<e,    de=n².

Indeed tyz=n(y+z), and 2x<p by the first-denominator bound. If p does not divide d, then d divides x² and (d/p)=−1. For the latter assertion, every prime factor q of x has (q/p)=(q/t) by quadratic reciprocity and 4x=p+t, with the supplementary law at 2. Transfer this equality multiplicatively to d. Modulo t, d≡−4x²; x is a unit and (−1/t)=−1. This proves the assertion, including for composite d and t.

In the branch with only z divisible by p, d=4xy−p(x+y) and

    (4x−p)(4y−p)=p²+4d,    z=pxy/d.

The last identity follows by clearing the original denominators. Conversely, for a height d coprime to p, write d=Dc² with D squarefree, L=Dc. Take a positive divisor t of p²+4d with t≡−p modulo 4L, t²<p²+4d and t<p. Its complementary divisor is also −p modulo 4L because p is a unit there. The ordered factors give x=(p+t)/4, y=(p+(p²+4d)/t)/4, both multiples of L, hence d|xy and d|x². The equation gives the displayed z, with z>y since d≤x²<px. These conditions recover all triples of this type. Together with the factorization 4hp+1 for two p-multiples in height-factors.md this supplies both searches.

The reciprocal height d in this branch satisfies 80d≤(p+7)², attained at every prime p≡73 modulo 120. To check the bound put m=x²/d. From t|px+d and 4x=p+t we obtain t|4m+1, since d is a unit modulo t. The positive quotient (4m+1)/t is 3 modulo 4. For t=3, x≡1 modulo 6 forces m odd, and m≡2 modulo 3 gives m≥5. For t≥7 one has 4m≥3t−1. Use 16dm=(p+t)² and

    (3t−1)(p+7)²−20(p+t)²=(t−7)(3p²+2p+7−20t) ≥ 0.

For p=120j+73 put b=6j+4. The triple (5b,5b(3b−1),5p(3b−1)) attains equality at t=7.

## Ceiling and exact threshold

Let ℓ be the least positive quadratic nonresidue modulo p. In either branch d≥ℓ: a positive multiple of p is also at least ℓ. For hard primes ℓ≥5 by the supplementary law at 2 and reciprocity at 3. The exact formula is

    z/p⁴ = (1+t/p)²/(16td) + (1+t/p)/(4tp²).

Both terms decrease as t increases in 0<t<p, since (p+t)²/t=p²/t+2p+t is strictly decreasing there. The first term strictly decreases with d. Substituting t=3 and d=ℓ gives 48ℓz≤p(p+3)[p(p+3)+4ℓ]; substituting d=5 gives the unconditional ceiling. Equality requires t=3,d=5, hence 5 divides x=(p+3)/4. Conversely p=120j+97 gives x=30j+25, y=1200j²+1970j+810, z=p(6j+5)y, attaining the ceiling. These bounds, both equality families and the nonresidue assertion are checked in UpperLargest.lean.

For the threshold, the smallest hard prime is 73. For t≥11,d≥5 the exact formula is below 1/600, as seen by substituting t=11,d=5,p=73 in its right-hand side. It also decreases with p at fixed t,d. The same check works for t≥7,d≥7 and for t≥3,d≥17. At t=7 one cannot have d=6: it is below p and (6/p)=1. At t=3 and d<17 the factor must divide the odd number x² and satisfy d≡−px≡2 modulo 3. Thus exactly three pairs remain: (3,5), (3,11), (7,5). Each gives a value strictly above 1/600 whenever it exists, since 16td<600.

For these small pairs the criterion is d|x² and t|px+d, or equivalently p≡−t modulo 4L(d) and p²≡−4d modulo t. To see sufficiency, e=(px)²/d is integral and e≡−px modulo t, because d≡−px is a unit there. Recover y=(px+d)/t and z=(px+e)/t; t<p and d<px give strict ordering. Simplifying the three pairs gives the three progressions in the opening statement. Relative to p≡1 modulo 24, the three contributions in the specified order after excluding earlier cases are 1/4, 3/40 and 3/40 by the prime number theorem in fixed progressions. A direct divisor check through 500000 gave 2074 positives among 5137 hard primes and no discrepancy.

## Limiting law

Let M(p) be the largest possible z, defined as zero when no strict solution exists. Over hard primes p≤X, the empirical distributions of M(p)/p⁴ converge weakly to a purely atomic probability distribution. Its positive atoms can occur only at 1/(16k) for positive integers k. It has no mass at zero; its three largest atoms are at k=15,33,35 with the respective masses above.

Here are details. For each fixed t≡3 modulo 4 and d≥1, the existence of the corresponding triple, for all sufficiently large p, is given by the two congruences in the preceding paragraph. Primes dividing d or t are then irrelevant. Thus the finite tests with td≤K, and every Boolean combination of them, have relative densities. On a hit the normalized z tends to 1/(16td), uniformly over any fixed finite list. For all remaining pairs the exact formula and t<p give z/p⁴≤1/(4K)+1/(6p²). The finite maxima therefore approximate the full maxima with a uniform error tending to zero as K increases. Equivalently, on the inverse limit of reduced residue classes conditioned on p≡1 modulo 24, with its uniform probability, the limit variable is the supremum of 1/(16td) over congruence hits (zero on no hits). A nonempty set of hits has a least product td, proving the support assertion.

To exclude an atom at zero, choose any finite list of odd primes d>3. The chances that a random hard prime class is a quadratic residue at every d in the list are 2 to the negative list length, by the Chinese remainder theorem. Fix one d and a unit class p≡r modulo 24d with (r/d)=−1 and r≡1 modulo 24. Use auxiliary primes t≡−r modulo 4d, t not dividing 24d. Here t≡3 modulo 4, and quadratic reciprocity gives (d/t)=(r/d)=−1, so (−4d/t)=1. Each such t supplies two reduced residue classes for p modulo t which hit the pair (t,d). On the fixed base class these events are independent for any finite list of distinct t. The reciprocal sum of the primes in this progression diverges, so the probability of missing all of them is zero, by the product of 1−2/(t−1). Taking increasingly many d excludes mass at zero. This argument is a density assertion and does not settle individual exceptional primes.

The distribution and the exact threshold classification are written proofs. For classical background on the prime-input types see Elsholtz and Tao, arXiv:1107.1010. No priority claim is intended.
