# A fixed-first-denominator transfer and six linear tests

Let p≡1 modulo 24 be prime. A strict solution means 0<x<y<z and 4/p=1/x+1/y+1/z. At a fixed first denominator x with s=4x−p dividing p−1, the number of strict solutions with exactly one multiple of p is **twice** the number with two multiples. This permits transfer even at some primes where the two constructions have disjoint sets of reduced free ratios.

## The transfer

Write n=px. Each strict triple at x corresponds bijectively to an unordered pair of factors D,E of n² with DE=n² and both congruent to −n modulo s. The remaining denominators are (n+D)/s and (n+E)/s in increasing order. Here 3≤s<p and x<p/2 by the first-denominator bound. Equality D=E would force s dividing 2n, impossible since gcd(s,n)=1. Conversely s<p guarantees that both remaining denominators exceed x.

Suppose p≡1 modulo s. In a factorization DE=p²x², distribute the two copies of p after choosing d,e with de=x² and d≤e. Since p is 1 modulo s, every distribution has the right residues exactly when d≡e≡−x modulo s. The middle case d=e=x is impossible since s>2 and gcd(x,s)=1. Thus each eligible d<e gives three distinct unordered pairs

    {pd,pe},                 {d,p²e},                {e,p²d}.

There are no coincidences by unique factorization and p∤x. Reducing the recovered denominators modulo p gives two multiples in the first case and one in each of the others. Explicitly put A=(x+d)/s, B=(x+e)/s, k=(p−1)/s. The triples are

    (x,pA,pB),      (x,A+kx,p(B+ke)),      (x,B+kx,p(A+kd)).

Since d,e≤x²<p² the order displayed is strict. The three strict solutions are verified in TripleTransfer.lean. Exhaustion and the resulting count use the factor correspondence above.

## Two endpoint counts

Set U=(p+3)/4 and V=(3p+1)/4. For n≡1 modulo 6 define, using exact prime-power divisors,

    C(n) = [τ(n²) − ∏_{q^a ∥ n, q≡1 mod 3}(2a+1)] / 4.

Exactly 3C(U) solutions have x=U, the smallest arithmetically possible first denominator. Exactly C(V) have z=pV, the smallest arithmetically possible last denominator of a solution with just one multiple of p. These two sets are disjoint.

For the first count use s=3. The divisors of U² congruent to 2 modulo 3 occur in complementary pairs. The sum of the quadratic character modulo 3 over all divisors is exactly the product in C(U), since the alternating sum from exponent 0 through 2a equals 1. Thus there are C(U) unordered pairs, each giving the three triples above.

In the one-multiple case z=pB and p divides 4B−1 by reduction of (4B−1)xy=pB(x+y). Thus 4B−1=pr with r≡3 modulo 4, and B≥V. For B=V the remaining equation is 3xy=V(x+y), giving (3x−V)(3y−V)=V². Both factors are positive and congruent to 2 modulo 3. Every complementary pair gives x<y<pV, since y≤(V+V²)/3<pV. Neither is divisible by p: reduction of 3xy=V(x+y) shows that if one is divisible then both are, but the smaller satisfies x≤2V/3<p. The same divisor count gives C(V). If x=U and z=pV at once, the equation forces y=UV/2, impossible since both U,V are odd. Each endpoint occurs exactly when its input U or V has a prime divisor 2 modulo 3.

## Six tests for an individual prime

Any one of the following six hits proves existence at p.

| Integer to factor | Prime factor giving a hit | Construction |
|---|---|---|
| p+1 | 3 modulo 4 | Common reduced ratio in paired-ratios.md |
| 4p+1 | 3 modulo 4 | Two p-multiples of height one |
| (p+3)/4 | 2 modulo 3 | First endpoint, three solutions per pair |
| (3p+1)/4 | 2 modulo 3 | Last endpoint with one p-multiple |
| p+2 | 5 or 7 modulo 8 | Inverse integral ratio with k=2 |
| 2p+1 | 5 or 7 modulo 8 | Direct integral ratio with k=2 |

For height one, a prime factor 3 modulo 4 of 4p+1 has complementary factor 3 modulo 4. The factors differ since 4p+1 cannot be a square for prime p>2. Writing them as 4A−1,4B−1 with A<B gives p+A+B=4AB and the triple (AB,pA,pB). Conversely such a factorization forces a prime factor 3 modulo 4. For the last two rows the integer N being tested is 3 modulo 8 and divisible by 3. It has a divisor q≡7 modulo 8 exactly when there is a prime factor 5 or 7 modulo 8: multiply a factor 5 modulo 8 by 3 if necessary. Without either kind, every divisor is 1 or 3 modulo 8. Put b=N/q, so b≡5 modulo 8 and 1<b<p. In the inverse case set m=(q+p)/8; in the direct case set m=(q+1)/8. The inverse triple is (2m,2bm,pbm), the direct one is (bm,2pm,2pbm), to be sorted. These follow either by substitution or from the linear divisor identities with a=1,k=2. Thus each row characterizes its indicated construction.

The number of hard primes ≤X missing all six rows is O(X/(log X)^4). Indeed for every prime r>11 the six potentially forbidden roots for p are −1,−1/4,−3,−1/3,−2,−1/2, all distinct and nonzero modulo r. Include a root when r belongs to the prime classes indicated in its row, and always exclude the root zero for the primality of p. The local count of excluded classes is

    ν(r)=1+2·[r≡3 mod 4]+2·[r≡2 mod 3]+2·[r≡5 or 7 mod 8].

Its average over reduced classes modulo 24 is 4. For completeness discard p≤Y=X^(1/100), sieve with r≤Y, and use the arithmetic large sieve with level sqrt(X). The full squarefree denominator weight using local factors ν(r)/(r−ν(r)) has total of order (log Y)^4 by Mertens' theorem in fixed progressions. After normalization its mean log modulus is at most 7 log Y+O(1). Thus a constant fraction of its weight survives truncation at sqrt(X), giving the bound. This estimate records the strength of these six particular tests.

An independent enumeration of strict triples below p=2000 verified the transfer counts at all 61 admissible shifts dividing p−1 over 30 hard primes, and both endpoint counts and disjointness. A smallest-prime-factor sieve through p=1000000 found 9732 hard primes. Of these 9600 hit at least one row, 132 missed all six, and the first miss was 3049. Each row was the only hit for some inputs (counts in table order: 162,77,65,109,88,166). For all 132 misses we separately enumerated divisors of (px)² in order of increasing s=4x−p, checking the cleared equation and strict ordering for the first witness. At p=3049 this gave s=11 and (765,213430,32654790). The greatest first successful shift in this finite residual set was 59, attained only at p=806521. A miss refers only to these six constructions. Pointwise existence remains open.
