# The first three normalized indices and the global maximum when index one fails

For an ordered solution of 4/p = 1/x + 1/y + 1/z with positive x < y < z, put g = gcd(x,y,z), j = x/g. Throughout, p is a prime congruent to 1 modulo 24. Write m(p) for the largest possible g when a solution exists. The following results concern individual primes and counts up to X.

* Failure at j=1 is equivalent to p+1 being primitively represented by the sum of two squares. There are asymptotically between positive constant multiples of X/(log X)^(3/2) such primes.
* Apart from O(X/(log X)^(5/2)) primes among those failures, j=2 succeeds and gives the global maximum. It can be computed from the least weighted prime factors of p+2 and 2p+1.
* For every chosen admissible finite pair of least weights described below, the number of hard primes up to X failing j=1 and realizing that exact pair is again between positive constant multiples of X/(log X)^(3/2). The constants depend on the pair.
* The number simultaneously failing at j=1,2,3 is O(X/(log X)^(7/2)). An exact test uses the prime factors of five integers.

## The tests

Use the prime normalization and the three large-gcd rows proved in large-gcd.md. The row j=1 succeeds exactly when (p+1)/2 has a prime factor 3 modulo 4. Failure therefore means that every odd prime factor of p+1 is 1 modulo 4. Since p+1 has 2-adic valuation one, this is equivalent to a representation p+1=u²+v² with gcd(u,v)=1. In one direction reduce a primitive representation modulo any prime 3 modulo 4. In the other, in the Gaussian integers take the factor 1+i and, for each split prime power, allocate its full exponent to one prime above it. The product and its conjugate have no common odd prime factor, and its norm has valuation one at 2, yielding coprime coordinates.

Conversely every prime p>3 of the form u²+v²−1 with coprime u,v is hard. Parity and primitivity force both coordinates odd, whence p≡1 modulo 8. Modulo 3 the norm is nonzero by primitivity, and cannot be 1 since p>3 is prime; hence p≡1 modulo 3.

For N=p+2 or 2p+1 define B(N) as the least of the following weights over prime divisors r of N, taking infinity if the list is empty:

    r for r ≡ 5 modulo 8,       3r for r ≡ 7 modulo 8.

In the j=2 row belonging to N the exact largest gcd, when present, is (p+N/B(N))/8. Indeed q divides N and must be 7 modulo 8. Its complementary divisor b is 5 modulo 8 since N≡3 modulo 8. Minimizing b maximizes g. Every displayed weight is itself an eligible b: 3 divides both linear forms and the prime r in the second case is different from 3. Conversely a divisor b≡5 must have a prime factor outside {1,3} modulo 8 since those classes form a subgroup. For such a factor r≡5, b≥r. For r≡7, b/r≡3 so b≥3r. These are the kernel-checked lemmas in LowerMaximum.lean. Thus the row is empty exactly when every prime factor of N belongs to {1,3} modulo 8.

If j=1 fails and at least one j=2 row succeeds, the larger available value from the two rows is m(p): the three rows exhaust all solutions above p/8, and each available value exceeds p/8.

For j=3 the only direct split is ab=3 with a+b=4, leaving no shift congruent to 3 modulo 4. The inverse rows require a divisor q≡11 modulo 12 of p+3 or 3p+1. Both numbers have valuation exactly two at 2. Passing to n=(p+3)/4 or (3p+1)/4 leaves exactly the same eligible q. Every such q produces a valid triple: the complementary factor in the original number is at least 4, exceeding both possible a (1 or 3). The odd n are prime to 3. A row is empty precisely when its prime factors modulo 12 all lie in {1,5}, or all lie in {1,7}. Each is a subgroup omitting 11. Conversely a prime 11 is a witness by itself, and a prime 5 and a prime 7 together give a witness. When p≡25 modulo 48 both n are 7 modulo 12 and only the subgroup {1,7} can occur.

## Prime counts

Use Theorem 1.1 of E. Fuchs, C. Hsu, J. Rickards, D. Schindler and K. Stange, *Primes represented by shifted quadratic forms: on primitivity and congruence classes*, arXiv:2504.20289. Take f=u²+v², D=−4, A=−1, B=1. The form is positive definite, primitive, and its leading coefficient is coprime to 2D; the discriminant is not 5 modulo 8. With auxiliary modulus 1 this gives the two-sided bound for j=1 failures. The same theorem gives a lower bound of this order in each fixed class l modulo odd M with gcd(l(l+1),M)=1.

Let B₁ and B₂ be any two weights from the prime list above with different underlying primes. Prescribe by congruences that B(p+2)=B₁ and B(2p+1)=B₂. At the two underlying primes impose the required root p=−2 or p=−1/2, respectively. At any prime whose weight is smaller than the desired weight for a row forbid that row's root. At each prime avoid 0 and −1. At all primes involved (at least 5), these four residues are distinct, leaving an available residue even at 5. At a forced prime the forced root is compatible with every prohibition. The Chinese remainder theorem yields a class satisfying the shifted-form theorem. Each prime counted there automatically fails at j=1 and has the prescribed two minima. Conversely the same underlying prime cannot occur for both minima since gcd(p+2,2p+1)=3. This proves the claimed attainability with the stated order of magnitude.

In particular **the accumulation values of m(p)/p along primes failing j=1 but succeeding at j=2** are precisely

    1/8,   (1+1/B)/8,   (1+2/B)/8,

where B runs over the weights above. Each non-endpoint value occurs as a limit on a fixed progression intersected with the primitive shifted-form primes, of order X/(log X)^(3/2): force its row's minimum and choose the other minimum sufficiently large. To reach the endpoint let both prescribed minima tend to infinity and choose increasingly large primes. For necessity, on a subsequence one row always supplies the maximum, and its integer minimum either stabilizes on a further subsequence or tends to infinity.

## A barrier for bounded searches on these primes

Fix H and T. There are ≫_{H,T} X/(log X)^(3/2) hard primes through X at which j=1 fails, j=2 succeeds, and **every solution with j≤H has shift 4x−p>T**. In fact all these small-index solutions are inverse triples. Thus even allowing an arbitrary fixed finite number of normalized indices does not give a uniform bound on the shifts needed for them.

Take p≡1 modulo the odd part of lcm(1,...,max(H+1,T,3)). Impose two fresh distinct large least weights in the j=2 rows as above, forbidding every smaller weight outside the already fixed modulus as needed. The prescriptions are compatible: at an odd prime above 3 the residue 1 hits neither row, and 3 never gives a weight. The shifted-form prime theorem therefore still supplies the stated lower bound.

Suppose first that an inverse row at j=ac≤H gives an odd shift q=4gj−p≤T. Its divisor identity q | pa+c implies q | a+c since the modulus includes the full odd prime powers of q. In a direct row write j=ac after naming its two factors a,c. Its shift q always divides a+c, so q≤H+1 without first assuming q≤T. In both cases gcd(a,c)=1, q≡3 modulo 4, and q is coprime to ac because it divides a+c.

Write ac=2^e d with d odd. Since p≡1 modulo d and p≡−q modulo 4ac, we have −q≡1 modulo d. By quadratic reciprocity for Jacobi symbols, (−q/d)=(d/q) as q≡3 modulo 4. Thus (d/q)=1, including d=1. If e>0 then p≡1 modulo 8 implies q≡7 modulo 8 and hence (2/q)=1. Consequently (ac/q)=1 in all cases. On the other hand c≡−a modulo q gives (ac/q)=(−1/q)=−1, a contradiction. This excludes every direct row with j≤H and every bounded-shift inverse row. It does not exclude large-shift inverse solutions; two j=2 rows were deliberately ensured.

For a numerical example, at p=5307481 the only successful indices up to 6 are 2 and 6. Their least shifts are respectively 3639 and 113327. The smaller gives the triple (1327780,1936567130,20556586495399060).

## Simultaneous exceptions

For the simultaneous upper bounds use the arithmetic large sieve as in fixed-shift-exceptions.md. For failure of all rows through j=2 there are three linear forms p+1, p+2, 2p+1. For failure through j=3 add p+3 and 3p+1. For each form failure requires all of its prime factors away from 2 and 3 to belong to a specified subgroup of index two in the units modulo 4, 8 or 12. Take the finite union over subgroup choices. Exclude primes dividing the coefficients, moduli or pairwise determinants. All remaining roots of the distinct linear forms are distinct and nonzero. Sieve out p=0 modulo each small prime and the root of each form when the sieving prime lies outside its assigned subgroup. For t forms the sum of excluded residues weighted by reciprocal prime is (1+t/2) log log Y + O(1), by Mertens in fixed progressions. With Q=√X and Y=Q^ε for sufficiently small fixed ε, the large-sieve denominator is ≫ (log X)^(1+t/2): its full Euler product has this order, and under the normalized product weights the mean log d is at most (1+t) log Y+O(1), so a fixed fraction lies below Q. The O(Y) small p are harmless. Taking t=3 and 5 proves the bounds.

The script first_three_indices.py compared the factor tests and the exact j=2 maximum with enumerated normalized triples for all 82887 hard primes up to ten million. The counts missing all indices up to 1, 2 and 3 were 39542, 4123 and 1467 respectively. The first prime missing all three was 1201. The counting results use the cited analytic theorem and a written sieve argument. No estimate here forces success at every individual prime.
