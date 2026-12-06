# Exact excess, divisor distribution, and simultaneous strict solutions at prime inputs

Let p ≡ 1 modulo 24 be prime. For a strict triple with just the largest denominator C divisible by p, write the other denominators A<B and define the positive integer excess r=4AB−p(A+B)=pAB/C.

For every fixed r and p>2r coprime to r, put K=p²+4r, let k₀ be the largest integer with k₀² dividing r, and put L=r/k₀. The exact number of triples with this excess is

    ½ #{f | K : f ≡ −p modulo 4L}.

It vanishes whenever (r/p)=+1. Among hard primes with (r/p)=−1, the ratio of this count to τ(K) converges in relative density to 1/φ(4L), provided the prime class is nonempty. For every k dividing k₀ the proportion of these triples with gcd(A,B,C)=r/k² tends in the same sense to φ(k)/k₀. There are no other possible gcd values.

There is also a simultaneous existence result at growing r. Write U=log log X. For every B₀>0 some c>0 has the following property, for sufficiently large X. Apart from O(X/((log X)U^B₀)) primes in [X,2X], every hard prime p has strict triples for **every** integer r≤cU/log U with (r/p)=−1, with exact excess r and exact triple gcd r. For each such r there are at least cU/(r log U) distinct first denominators A=(p+q)/4 with prime q≤X^(1/100). This prescribes the full excess rather than just its squarefree part.

## Exact factor criterion

We have (4A−p)(4B−p)=K, and both factors are positive. As p>2r, K lies strictly between p² and (p+1)². With A<B, the smaller factor f is below √K, and the larger is h=K/f. Since C=pAB/r and p is coprime to r, integrality requires r|AB. The excess identity then gives r|A+B, hence r|A², equivalently L|A. This says f ≡ −p modulo 4L. Conversely that residue gives h ≡ −p modulo 4L since K ≡ p² modulo 4L. Thus A=(p+f)/4 and B=(p+h)/4 are both multiples of L, so r|AB. Now C=pAB/r>B, and clearing fractions gives the strict triple. Only C is divisible by p because 4AB ≡ r modulo p. Complementary factors give the same triple, exactly twice in the full divisor sum.

Let g=gcd(A,B) and write A=ga, B=gb. Then r=gk with k=4gab−p(a+b) coprime to ab and to p. Since r divides AB, k divides g. Thus k|k₀ and g=L times a divisor of k₀. With m=r/k² we have g=mk and C=m p ab, giving gcd(A,B,C)=m. For each L|v|r, the additional condition v|g is equivalent to f ≡ −p modulo 4v, by the same complementary factor argument.

## Distribution at fixed excess

Fix such a v and let H be the kernel on units modulo 4v of the quadratic character χ of the imaginary quadratic field Q(√(−r)). Its fundamental discriminant divides 4v in absolute value. The character is odd and nontrivial. Every prime factor q of K is coprime to 4v and splits in this field, since p² ≡ −4r modulo q. Thus every divisor lies in H, and −p lies in H exactly when (r/p)=−1.

For density one in each fixed admissible prime progression, the normalized divisor counts on H become equidistributed in the sense of convergence in density. To prove this, fix g in H. Primes q ≡ g modulo 4v have divergent reciprocal sum. Omit primes dividing 2r and the fixed progression modulus. The event that q divides K exactly once has probability 2/q on primes in the progression: there are two nonzero roots modulo q, both lifting uniquely modulo q². For each finite set of q these events are independent in limiting density by CRT and the prime number theorem in fixed progressions. The mean diverges as the finite set increases and the variance is at most the mean. Thus the number of such prime factors of K in class g tends to infinity in probability.

For any nontrivial character ψ of H choose g with ψ(g)≠1. Each such prime factor of exact exponent one multiplies the normalized divisor Fourier coefficient by (1+ψ(g))/2 of absolute value strictly below one. All other local factors have absolute value at most one. Finite-group Fourier inversion proves uniformity. There are |H|=φ(4v)/2 classes in the support. The exact triple count with v|g, divided by τ(K), thus tends in density to 1/φ(4v). There is at least one progression with (r/p)=−1 precisely when the squarefree part of r has a prime factor at least five: the contributions from 2 and 3 are trivial at hard primes, and CRT and reciprocity handle the other primes.

Relative to all fixed-excess triples, the proportion with v|g tends to φ(4L)/φ(4v)=L/v. These divisibility probabilities give g/L the same limiting distribution as gcd(j,k₀) for j uniform modulo k₀, by divisor inversion. Since k=r/g, this gives the stated φ(k)/k₀ formula.

## Uniform simultaneous result

Fix r≤cU/log U and a reduced class a modulo m=lcm(24,4r) with a ≡ 1 modulo 24 and (r/p)=−1 there. In the progression q ≡ −a modulo 4r every prime q outside 2r splits in Q(√(−r)), as above. For Y=exp(U²), z=X^(1/100), partial summation and Siegel–Walfisz give, uniformly in these moduli,

    Σ_{Y<q≤z, q≡−a (mod 4r)} 1/q ≫ U/φ(4r).

Indeed the main logarithmic interval has length log log z−log log Y=U−O(log U), and the uniform exponential error beyond Y is negligible. Split the primes in this sum into disjoint sets each having reciprocal sum between D log U and D log U+1, stopping with a possible short remainder. Take D large depending on B₀ and then c small. There are ≫ U/(r log U) full sets.

If p in class a lacks q|K in one given set, sieve the integers p=a+mn in [X,2X]. At primes q≤z not dividing m exclude the zero residue for p. For q in the given set also exclude the two distinct nonzero roots of p² ≡ −4r modulo q. The elementary Selberg upper-bound sieve bounds the count by

    O(X/(φ(m) log X) exp(−2 Σ_set 1/q) + X^(1/2)(log X)^8).

For details, let ρ(q) be the number of excluded residues, at most three. At squarefree d the counting error is at most ρ(d). Use Selberg weights supported on d≤W=X^(1/4), of absolute value at most one. Their total remainder is bounded by Σ_{d≤W²} 3^ω(d)ρ(d) ≪ W²(log X)^8. The Selberg denominator Σ_{d≤W} μ²(d) ∏_{q|d}ρ(q)/(q−ρ(q)), restricted to sieving primes, is bounded below by a constant times the untruncated Euler product. In that product the independently selected primes have probabilities ρ(q)/q, so the expected log d is at most (3+o(1))log z. Markov's inequality at log W=25 log z proves the lower bound. Mertens' product over the sieving primes gives the displayed estimate; the removed primes dividing m cost at most m/φ(m).

An empty set costs a factor at most U^(−2D) in the main term. Sum over classes a, r and the full sets (there are O(U²) choices of r and set index per class, with the sum over a cancelling the 1/φ(m) weight). The accumulated remainders are negligible. At every remaining prime each full set supplies a different prime q|K with q ≡ −p modulo 4r. It is smaller than p; the factor formula gives a distinct A and both A,B divisible by r, so the triple gcd is exactly r. Reducing the constant c if necessary yields the claimed simultaneous bounds. The result leaves an exceptional set of primes and supplies no pointwise upper bound for its largest member.

FixedExcess.lean checks the square-divisibility equivalence, strict construction and normalized gcd calculation. The distribution and sieve deductions are written proofs. The independent enumeration in fixed_excess.py compared 3036 eligible (p,r) pairs at p≤5000, r≤40 with exhaustive triples and matched all 294 solutions. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Standard analytic tools used above include the prime number theorem in fixed arithmetic progressions, Siegel–Walfisz and the Selberg upper-bound sieve (see Friedlander and Iwaniec, Opera de Cribro). The strict conjecture remains open here.
