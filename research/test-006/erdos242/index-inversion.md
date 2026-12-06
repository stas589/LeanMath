# The first normalized denominator can miss the largest common divisor

For a prime p ≡ 1 (mod 24), consider ordered positive triples solving 4/p = 1/x + 1/y + 1/z with x < y < z. Put g = gcd(x,y,z) and j = x/g. For every prime

    p = 271320k + 54601,   k ≥ 0,

a solution exists at j = 5, but the unique largest g among **all solutions with j ≥ 5** occurs at j = 6. This progression contains infinitely many primes by Dirichlet's theorem since gcd(271320,54601) = 1. Its first term 54601 is prime. The restriction j ≥ 5 matters.

## Construction and optimality

Set u = (p+19)/20, b = (p+5)/19 and v = (23p+1)/408. The index-5 triple is (5u,5bu,pbu); the index-6 triple is (6v,17v,102pv). All these numbers are positive integers. The triples satisfy the identity by substitution and are strictly ordered. Their exact common divisors are u and v, since p ≡ 1 and b ≡ 4 modulo 5 and gcd(6,17)=1. Moreover v-u = 1729k+347.

Use the exhaustive prime normalization in large-gcd.md. Every competitor with g ≥ v has j < p/(2v) < 9 by the strict bound 2x < p. Thus 5 ≤ j ≤ 8. In the direct branch j = ab and the shift 4jg-p divides a+b ≤ j+1 ≤ 9. Consequently g ≤ (p+9)/20 < v.

In the inverse branch write j = ac, a < b, and 4gabc = p(a+b)+c. Multiplying 408g ≥ 23p+1 by abc gives

    p [23abc − 102(a+b)] ≤ 102c − abc < p.

Hence 23abc ≤ 102(a+b), so (23j-102)b ≤ 102a. Since j ≥ 5 and a ≤ 8 we have b ≤ 62. The equation for g also forces

    gcd(271320(a+b),4abc) | 54601(a+b)+c.

Among 1 ≤ a,c ≤ 8 and a < b ≤ 62 with 5 ≤ ac ≤ 8, the two filters retain exactly (a,b,c) = (6,17,1). This finite enumeration is kernel-checked in IndexInversion.lean, together with the necessity of the filters, the two identities and the order comparisons. Substitution fixes g = v. This proves uniqueness in the stated range.

## Exact finite census

For all 82887 primes p ≡ 1 (mod 24) up to ten million, write m(p) for the largest exact gcd of a strict solution. The least integer H such that 4H m(p) > p has the following distribution.

| H | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Number of primes | 43345 | 35419 | 2656 | 742 | 519 | 188 | 5 | 6 | 6 | 1 |

The least ratio m(p)/p is 140468/5101441. At that prime the unique maximizing triple is (1545148,7304336,409889030629936), with j = 11. Up to one million the least ratio is 9609/345601. At nine primes through ten million every maximizer occurs strictly after the first successful j. The first is 2943649 (5 to 6), and 6157369 gives 8 to 10.

The script gcd_frontier.py factors the linear expressions at each j to enumerate both normalization branches. It checks each triple's strict identity and exact gcd. Once 2gj ≥ p for the best g already found and the next j, every remaining candidate has smaller gcd. At the two range extrema the script independently loops over possible gcds at or above the computed maximum and tests divisibility by 4jg-p without factoring the linear forms. These are finite bounds; the argument gives no uniform threshold for all primes.
