# Positive polynomial identities in the coordinates of a definite quadratic form

Let P be a real quadratic polynomial in at least two variables whose homogeneous quadratic part is positive definite. Suppose real polynomial denominators A,B,C give a rational-function identity

    n/P = 1/A + 1/B + 1/C,      n a positive constant,

and all three denominators are positive at one real point with P>0. Then all three are polynomials in P alone. In particular allowing a formula to see the individual coordinates of p=u²+v² or p=u²+v²−1 does not enlarge the class of positive three-term polynomial identities. This result allows arbitrary degrees, translations of the quadratic form, and repetitions among the denominators.

For rational P and rational denominators the resulting one-variable polynomials have rational coefficients. The theorem does not impose any polynomial ansatz on an individual integer solution.

## Two properties of a definite quadratic

The real region P>0 is connected: after a real affine change of coordinates it is the entire space, a punctured space, or the exterior of a ball. On the subset where all three denominators are positive, each is strictly larger than P/n. Thus this subset is both open and relatively closed in P>0. It contains the given point, so all denominators exceed P/n throughout that region.

Every nonzero real polynomial factor of a nonzero polynomial in P is itself in the ring R[P]. Here is a proof. Write P as the sum of squares plus a constant by an affine change. Over the complex numbers, every noncritical fibre P−λ is irreducible: a factorization would be the product of two affine linear forms, whose homogenized quadratic matrix has rank at most two, whereas the noncritical fibre has rank at least three. In dimension at least three the critical fibre is also irreducible, by the rank of its homogeneous part. In dimension two its two complex linear factors are conjugate, so in any real divisor they occur with equal multiplicity. For all remaining nonreal λ, conjugation pairs P−λ with P−conj(λ). Factoring a univariate polynomial in P now proves the claim, including multiplicities. In particular P is irreducible over the reals.

## The degree-two denominator forces all three

Restrict to a generic real line whose direction avoids the zeros of the leading homogeneous forms of A,B,C. If all three had degree greater than two, the sum of P/A,P/B,P/C would tend to zero at infinity, contradicting n>0. Choose one denominator A of degree at most two. The lower bound A>P/n in every direction at infinity makes its quadratic part positive definite. Hence A is a quadratic irreducible over the reals: a product of two real affine linear forms cannot have a positive definite quadratic part in dimension at least two.

Set T=nA−P. On P>0, T is positive. Clearing the last two unit fractions gives

    (TB−PA)(TC−PA)=(PA)².

Each factor on the left is positive there, since 1/B and 1/C are individually less than T/(PA). If A is proportional to P, the real factors on the left belong to R[P] by the factor property. Then TB and TC belong to R[P], so their divisors B,C do as well.

Otherwise P and A are distinct irreducibles. Unique factorization gives TB−PA=c P^i A^j for 0≤i,j≤2 and a real c>0. Reduce TB=PA+c P^i A^j modulo T and use A=P/n there. It follows that T divides

    P²/n + (c/n^j) P^(i+j).

This polynomial in P is nonzero even when i+j=2, because both coefficients are positive. The factor property forces T, and thus A, into R[P]. Both factors of (PA)² and both TB,TC then belong to R[P]; their divisors B,C belong as well. If the starting coefficients are rational, the powers of P have distinct total degrees, so comparing a nonzero leading monomial and subtracting successively gives rational univariate coefficients.

## What finite formulas miss on hard prime inputs

Take any finite list of triples of rational polynomials in u,v. A triple that is not an identity for P=u²+v² can work on at most O(√X) lattice points with P≤X: after clearing denominators the points lie on the zero set of a fixed nonzero polynomial. For all but finitely many integer u the polynomial in v has boundedly many roots, and each exceptional vertical line contributes O(√X) points. The same count holds for P=u²+v²−1.

For P=u²+v² every identity which gives a positive solution somewhere reduces to univariate polynomials by the theorem. Let M clear all their coefficients. At any prime p ≡ 1 modulo lcm(24,M), integrality of a particular triple would imply integrality at P=1. There its denominators are positive by connectedness, so three reciprocals of positive integers would sum to 4, which is impossible. All these primes are sums of two squares. Thus, except for O(√X) possible accidental successes up to X, this fixed reduced progression defeats the entire finite list at every representation, including changes of signs or order.

For P=u²+v²−1 the obstruction persists even when restricting to primitive representations of p+1. Write M=2^e M₀ with M₀ odd. By Theorem 1.1 of Fuchs, Hsu, Rickards, Schindler and Stange, applied as in first-three-obstructions.md to the form u²+v², shift −1 and auxiliary class 1 modulo M₀, at least a constant times X/(log X)^(3/2) primes up to X with p ≡ 1 modulo M₀ have p+1 primitively represented. For p>3 these primes satisfy p ≡ 1 modulo 24. Consequently p is a unit square modulo M, using the square criterion at powers of 2. Integrality of a univariate triple at p would give integrality on the whole class modulo M, and its values are positive for sufficiently large inputs. This contradicts the classical obstruction to a polynomial solution on a primitive square residue class (Schinzel, discussed before Proposition 1.9 in Elsholtz and Tao). Subtracting O(√X) accidental points leaves the same lower order of magnitude for the number of escaping primes. The constants can depend on the list.

The argument also applies if a recipe on a full affine lattice uses rational functions with rational coefficients that are integer-valued throughout a sufficiently far positive grid in lattice coordinates. Such a function is a polynomial. In one variable divide its numerator by its denominator, obtaining a rational-coefficient polynomial plus a proper fraction tending to zero. The polynomial values have bounded denominators; integer values therefore force the proper fraction to vanish eventually and hence identically. In several variables, fix large integer values of the other coordinates, discarding specializations where the denominator vanishes identically. Each slice is polynomial of degree at most the numerator's degree in that variable. The derivative one order higher vanishes on all such slices, so vanishes identically by Zariski density of the remaining grid. Over a rational function field in the other variables this implies polynomiality in the chosen variable. Repeating for each coordinate excludes every nonconstant irreducible factor of a reduced denominator. The hypothesis here is integrality on the grid; divisibility tests specific to prime inputs can leave that class of methods.

PolynomialRigidity.lean checks the degree witness on a line and the product identity in a commutative ring, under Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The rigidity theorem, the specialization arguments and their applications are written proofs. References: C. Elsholtz and T. Tao, arXiv:1107.1010; E. Fuchs, C. Hsu, J. Rickards, D. Schindler and K. Stange, arXiv:2504.20289. No claim of priority or proof of general existence is made.
