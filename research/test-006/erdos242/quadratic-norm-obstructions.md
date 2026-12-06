# Three simultaneous obstructions on the quadratic slice N=1+3t²

At every N=1+3·4^n with n≥2 the following three infinite lists of tests fail, throughout their meaningful ranges. The parameter t=2^n in this statement. The inputs have strict solutions by generalized-proth.md.

* No first denominator x=(N+s)/4 works for s=4v²−1, for any odd v coprime to 3.
* No choice of the other denominators works at z=N(sN+1)/4 for s=12v²−1, for any odd positive v.
* No direct height h=a(a+1) works for any positive a≡0 or 2 modulo 3. Here the direct test seeks a divisor f of 4hN+1 congruent to −1 modulo 4L(h), where L(Dc²)=Dc for squarefree D.

The first two assertions even exclude unordered decompositions with positive remaining denominators. For prime N the third excludes every strict two-multiple triple at the indicated height by the exact correspondence in height-factors.md. The 68-bit hard prime 221360928884514619393=1+3·4^33 and a strict solution at first shift 7 are certified in NormObstructions.lean.

No finite list of triples of rational functions in t can cover N=1+3·4^n at all positive exponents n with integral positive denominators. In fact each finite list misses all sufficiently large multiples of a suitable exponent. The successful construction in generalized-proth.md also uses the square root of t at even exponents. Thus the choice of parameter can change whether a finite list suffices for the very same inputs.

## Why the tests fail

Write t=2u. At the first shift x=v²+3u². Neither N nor x has a prime factor 2 modulo 3: both are odd, both are units at 3, and an odd such prime dividing a norm a²+3b² would divide a and b by quadratic reciprocity. For x use gcd(v,u)=1; the same calculation at N uses its coordinate 1. Since 3|s and N≡x≡1 modulo 3, the positive factor sy−Nx in (sy−Nx)(sz−Nx)=(Nx)² would be 2 modulo 3, impossible. Positivity follows by subtracting 1/x from the unit-fraction identity.

For the last denominator put B=(sN+1)/4=3(v²+s u²). In the imaginary quadratic character χ of squarefree discriminant −sf(s), every prime dividing B splits. Indeed s≡3 modulo 4, sf(s)≡3 modulo 4, (B,s)=1, and B is odd. The prime 3 splits since −s≡1 modulo 3. Any other prime dividing the primitive norm v²+s u² sees −s as a nonzero square, using gcd(v,u)=1. The character is odd, with conductor dividing s. The remaining equation sxy=B(x+y) would give a positive divisor sx−B of B² congruent to −B modulo s. All divisors of B² have character +1 while −B has character −1.

For the height test, b=2a+1 satisfies (b,2ht)=1 and b²=4h+1. Hence 4hN+1=b²+3h(2t)² is primitively represented. Put D=sf(3h). As 3|h, D divides rad(h) and hence L(h). The negative quadratic discriminant attached to −D divides 4L(h) in absolute value. Every prime of 4hN+1 is odd and coprime to 3h; the norm identity gives character +1. This excludes every divisor in the target class −1. All three proofs use t=2^n only for 4|t and the coprimalities: for general t divisible by 4, each listed test still fails if t/2 is coprime to the corresponding v in the first two lists, and t is coprime to b in the third.

## A composite-input sign and a finite-list obstruction

For any N≡1 modulo 8, consider any pair A,B of the three denominators, with positive excess r=4AB−N(A+B) coprime to N. Then (r/N)=−1 in Jacobi symbols, whether or not N is prime. Indeed C=NAB/r is integral, so r|AB and r|A+B, hence r|A². Put f=4A−N>0. The identity f(4B−N)=N²+4r gives (f,Nr)=1 and (−r/f)=1. As f≡3 modulo 4, (r/f)=−1. For the squarefree part D of r, D|A, hence f≡−N modulo 4D. The real quadratic character associated to D is even, so (r/N)=(r/f); for D=1 this immediately rules out the putative pair. NormObstructions.lean checks the sign from the cleared factor identities using the earlier shift_character lemma.

Consider any finite proposed list in Q(t). A nonpolynomial rational function is integral on only finitely many positive integers t: after division its polynomial part has bounded denominator and the nonzero remainder tends to zero. A triple that does not give a rational-function identity has only finitely many specializations satisfying the equation. It suffices to treat the remaining polynomial identities positive for large t. By quadratic-slice.md, applied over the reals after rescaling the variable by √3, every such identity either has all denominators even polynomials in t, or has a pair with a fixed positive excess r. That constant must be an integer at any integral specialization.

For each even identity write its rational polynomials in N. Choose a common modulus for their coefficient denominators. Require N to be a square unit modulo that modulus. Then an integral specialization would give a polynomial solution throughout that same primitive square class of N, excluded by the classical square-class obstruction (Elsholtz and Tao, arXiv:1107.1010, just before Proposition 1.9). For the non-even identities include all prime factors of their integer excesses in a finite set S. The same set may include any other finitely many primes.

Choose t highly divisible at 2 and congruent to 1 modulo all required odd prime powers. Then N is 1 at the required 2-power precision and 4 at odd precisions. In particular every prime in S has symbol +1 at N: use N≡1 modulo 8 for 2, and reciprocity with N≡1 modulo 4 for odd primes. No excess supported on S can occur in any solution. All old identities fail. For t=2^n the conditions hold for all sufficiently large multiples of the lcm of the orders of 2 at those odd moduli. These inputs are genuinely solved by the separate all-exponents theorem.

## Prime or semiprime inputs with any prescribed finite selections

One can additionally demand at most two prime factors if t is allowed to range over a progression of integers. Fix finite selections from all three failure lists, any finite rational-function menu in t and any finite S. In the preceding progression for t include enough odd primes to ensure the coprimalities with all selected v and b. Pick a fresh prime q≡7 modulo 24. Since (−6/q)=1, impose 3t²≡−2 modulo q. CRT leaves a progression of t. Every sufficiently large t there has N+1 divisible by q while all chosen tests, rational identities and S-supported excesses are still excluded.

In particular there are two explicit strict triples, even at composite N. Write B=(N+1)/q, d=(q+1)/4, M=(N+q)/4. Use (dB,Nd,NdB) and (M,BM,NBM); both identities follow on substituting qB=N+1. Here 1<B<N and N>q, ensuring strict order. They are distinct since the former has two N-multiples and the latter only one (B and M are units at N: use qB=N+1 and (q,N)=1).

Finally 1+3t² restricted to this progression is an irreducible positive quadratic with no fixed prime divisor. At primes dividing the progression modulus, N is a unit by construction; at any other prime one can impose t≡0. Iwaniec's theorem, Almost-primes represented by quadratic polynomials (Invent. Math. 47, 1978), gives infinitely many such N with at most two prime factors counted with multiplicity. Since N≡−1 modulo q with q≡3 modulo 4, these N are nonsquares, hence prime or a product of two distinct primes. Infinitely many prime values of this quadratic alone, or in the Proth subsequence, are not asserted.

The sign lemma, three norm identities, explicit sample prime and its triple are checked in Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Character and almost-prime arguments above are written proofs.
