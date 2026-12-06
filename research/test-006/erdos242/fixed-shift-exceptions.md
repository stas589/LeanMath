# Failure counts for prescribed first denominators

For a fixed positive integer s ≡ 3 (mod 4), let E_s(X) count primes p ≤ X, p ≡ 1 (mod 24), p > s, for which there is no strict decomposition with first denominator x=(p+s)/4. Then

    E_s(X) ≍_s X/(log X)^(3/2).

More generally, simultaneous failure at j distinct fixed shifts has upper bound O(X/(log X)^(1+j/2)), with the constant depending on the shifts. Consequently, in any finite collection of shifts and for each specified member s, the number of primes failing precisely at s in that collection is of order X/(log X)^(3/2). Among the primes failing at s, the proportion that also fail at any other member is O(1/√log X). No matching lower bound for two simultaneous failures is asserted.

Dahan proved the single-shift estimate for 7 and discusses related shifts in “Sieve dimension and search depth for the Erdős–Straus conjecture”, arXiv:2608.24035v2. The construction below uses the principal form of discriminant −s for every s, including imprimitive discriminants. We use Theorem 1.1 of Fuchs, Hsu, Rickards, Schindler and Stange, “Primes represented by shifted quadratic forms: on primitivity and congruence classes”, arXiv:2504.20289. No priority claim is intended.

## Lower bound at each shift

Put a=(s+1)/4 and F(u,v)=u²+uv+av². Take primes

    p=(s+1)F(u,v)−s,        gcd(u,v)=1.

The form is integral, primitive, positive definite, has leading coefficient 1 and discriminant −s. In Theorem 1.1 take A=−s, B=s+1 and auxiliary modulus 1. The shift is nonzero, gcd(A,B)=1, and B is even, including when −s≡5 (mod 8). All hypotheses hold. The number of distinct such primes up to X is at least a constant times X/(log X)^(3/2); discard p≤max(s,3).

These primes automatically satisfy the hard congruence. If s≡7 modulo 8 this follows modulo 8 directly. If s≡3 modulo 8 then a is odd and primitiveness forces F odd by reduction modulo 2. In both cases p≡1 modulo 8. Modulo 3 use 4F=(2u+v)²+s v². If s≡2 then p≡1 directly. If s≡0 then F is a square modulo 3 and p>3 rules out zero. If s≡1 then F cannot vanish modulo 3 because a sum of two squares vanishes there only when both entries vanish, violating primitiveness. The remaining possibility F≡2 would make p=2F−1 zero modulo 3. Thus p≡1 modulo 3 in each case.

At x=aF every prime divisor q of x has (q/p)=+1. For q=2 use p≡1 modulo 8. If an odd q divides a, then p≡1 modulo q. Otherwise q divides F. It cannot divide v by primitiveness. Modulo q we have p≡−s and pv²≡(2u+v)². Hence p is a nonzero square there (q≤x<p). Quadratic reciprocity gives (q/p)=+1 in both odd cases. But the fixed-denominator criterion requires some prime divisor of x with (q/p)=−1, as formalized in CharacterTest.lean. Thus this prescribed denominator fails. NormObstruction.lean verifies this obstruction for signed coordinates.

## Upper bound for simultaneous failures

For p larger than all the shifts, x=(p+s)/4 is a unit modulo s. The exact criterion in TwoTargets.lean allows any divisor d of x² with 4d≡−1 modulo s as a witness. On the units modulo s the map g ↦ −(4g)⁻¹ is an involution without fixed points: a fixed point would make −1 a square modulo s, whereas s has a prime factor ≡3 modulo 4. If prime factors of x occur in both members of an orbit, their product supplies d. Hence at a failed shift all prime factors of x lie in a set V_s of exactly half the unit classes, obtained by selecting one member of each orbit (either member for an empty orbit). There are finitely many choices for fixed s.

Fix shifts s_i and choices V_i. Put L=lcm(s_i). Ignore primes ℓ dividing 2L, any s_i, or any nonzero difference s_i−s_j. For the remaining ℓ, exclude residue zero for p, and exclude residue −s_i modulo ℓ whenever ℓ modulo s_i lies outside V_i. The latter exclusion is necessary since ℓ dividing p+s_i would divide x_i. These residues are distinct. Discarding finitely many additional small ℓ, the number ν(ℓ) of excluded residues is smaller than ℓ and at most j+1. By Mertens' theorem in fixed progressions,

    Σ_{ℓ≤Y} ν(ℓ)/ℓ = (1+j/2) log log Y + O(1).

Indeed the reduction map from units modulo L to units modulo s_i is surjective with equal fibers, so each complementary half contributes exactly one half. This calculation permits noncoprime shifts.

Here are details on the sieve bound. Set Q=√X and Y=Q^ε for a sufficiently small fixed ε>0. Count only p>Y, so primality justifies the excluded zero classes. The arithmetic large sieve bounds the count by O((X+Q²)/D), where D sums ∏_{ℓ|d} ν(ℓ)/(ℓ−ν(ℓ)) over squarefree d≤Q with prime factors among the sifted primes up to Y. The untruncated sum is the Euler product ∏(1−ν(ℓ)/ℓ)⁻¹, of order (log X)^(1+j/2). In the probability measure obtained by normalizing the untruncated weights, each ℓ is present with probability ν(ℓ)/ℓ. Thus the mean of log d is at most (j+1) Σ_{ℓ≤Y} (log ℓ)/ℓ ≤ (j+1)(log Y+O(1)). Taking ε<1/(4(j+1)) and applying Markov's inequality preserves at least half the weight at d≤Q. The discarded primes p≤Y contribute O(Y). Summing over the finitely many choices of V_i proves the upper bound. For the arithmetic large sieve in this form see K. Kedlaya, Analytic Number Theory, “A multiplicative large sieve inequality”.

For j=1 this matches the norm construction. For a finite list, remove the pairwise intersections with a specified E_s using the j=2 upper bound. This proves the claimed count of isolated failures. The estimate concerns fixed shifts, and does not decide the presence of a solution at every hard prime.

## A composite minimum

At p=2689 the first successful shift is 15. The shifts 3, 7, 11 and 19 fail, and 23 succeeds. The exact checks of both witnesses and exclusion of every other smaller first denominator appear in theorem composite_first. Thus replacing a successful composite shift by a smaller prime shift need not preserve solvability. This example still has a prime-shift solution.
