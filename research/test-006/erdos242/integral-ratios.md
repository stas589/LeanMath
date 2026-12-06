# Integral denominator ratios for strict Erdős–Straus decompositions

Every one of the 82,887 primes p ≡ 1 (mod 24) below 10,000,000 has a strict decomposition containing two denominators g and gb with 2 ≤ b ≤ 6,333 and p not dividing b. This particular uniform bound is optimal in the tested interval. For p = 7,444,441 the smallest such b is 6,333.

Run `python3 integral_ratios.py` with assertions enabled. The script sieves primes and visits b in increasing order. For each divisor t of b+1 it tests the two residue classes p ≡ −t and pt ≡ −1 modulo 4b. Only t ≡ 3 (mod 4) can contribute. Exhaustiveness for a fixed free ratio 1:b follows from theorem `ratio_classes` in ReducedRatios.lean. For every covered prime the script reconstructs, sorts and verifies the three positive denominators by integer multiplication. The finite computation is a Python result. The general ratio criterion is checked in Lean.

## A subfamily with two explicit solutions per divisor

Let p ≡ 1 (mod 24) be prime. For every positive divisor q ≡ 3 (mod 4) of p+1, put b=(p+1)/q, m=(q+1)/4 and M=(p+q)/4. The following triples are strict decompositions, after sorting:

- (bm, pm, pbm)
- (M, bM, pbM)

Indeed, bq=p+1, so p+b+1=4bm and 1+p(b+1)=4bM. Cross multiplication verifies the two decompositions. Here 1<b<p, since b is even and q≥3. Both m and M lie strictly between 0 and p. The first triple has exactly two denominators divisible by p and the second has exactly one. Within either triple the two denominators with the same divisibility status have ratio b. Thus distinct q and choices of triple give distinct solutions.

Consequently, for each fixed positive integer H, the proportion of primes p ≡ 1 (mod 24) admitting at least H strict decompositions with an integral free ratio tends to one. To see this, take a finite set of primes q ≡ 3 (mod 4), omitting 3. In the limiting distribution on primes p ≡ 1 (mod 24), the events q dividing p+1 are independent with probabilities 1/(q−1), by the Chinese remainder theorem and the prime number theorem for fixed arithmetic progressions. The sum of these probabilities diverges as the set increases, by divergence of reciprocal primes in the class 3 modulo 4. For each finite set the count has variance at most its mean. Chebyshev's inequality makes the limiting proportion with count below H arbitrarily small. This argument gives no bound on the largest exception and does not prove existence for every prime. The density argument here is a written proof.

For the type I and II distinction and related estimates on numbers of representations see C. Elsholtz and T. Tao, “Counting the number of solutions to the Erdős–Straus equation on unit fractions”, arXiv:1107.1010. No claim of priority is made.
