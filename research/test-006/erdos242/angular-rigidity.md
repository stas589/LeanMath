# Positive reciprocal identities are constant on every sphere of representations

Suppose a real parameter t ranges over an open interval and the available coordinates are vectors v₁,...,vₘ of dimensions at least two with

    ‖vⱼ‖² = aⱼ t+bⱼ > 0.

The radii may repeat. Let F₁,...,Fᵣ be real polynomials in all these coordinates and t, with any finite r. Suppose a rational-function identity on this family expresses a function of t as Σ 1/Fᵢ. If all Fᵢ are positive at one regular point, each Fᵢ, on the family, equals a polynomial in t alone. For rational coefficients, including the affine radii, the resulting polynomials have rational coefficients. Positive constant weights on the reciprocal terms are allowed by rescaling. This gives another proof of quadratic-coordinate-rigidity.md and extends it to multiple simultaneous representations and any number of summands.

In particular, when a hard prime p has a primitive representation of p+1 by two squares, it has both p=u²+v² and p+1=A²+B². A single positive polynomial identity using all four coordinates gains no dependence on any of them beyond p. This includes arbitrary choices of signs and order in both representations. The assertion concerns identities on the simultaneous real family. It does not impose an identity on formulas that work only at specially chosen integer points.

## Rotation lemma

Let f₁,...,fᵣ be real-valued trigonometric polynomials in an angle θ, positive at θ=0, whose reciprocal sum is constant on a neighbourhood of 0. Put z=exp(iθ). Each fᵢ is a Laurent polynomial Σ cⱼ zʲ with c₋ⱼ=conj(cⱼ). The reciprocal identity holds as a rational identity in z because a nonzero polynomial cannot have infinitely many roots.

If fᵢ is nonconstant, its least exponent equals −dᵢ for some dᵢ>0. Thus its reciprocal vanishes at z=0. A constant fᵢ stays equal to fᵢ(0 in angle coordinates) throughout. At z=0 the identity says that the constant terms alone give the whole reciprocal sum. At z=1 the contributions of every omitted term are strictly positive. Hence there are no omitted terms: every fᵢ is constant. The same proof works with only a real open arc of validity; positivity on the whole circle is unnecessary.

## From rotations to a polynomial in t

Rotate one vector in one coordinate plane, holding t and every other vector fixed. Each polynomial denominator along this orbit is a real trigonometric polynomial. Starting at a positive point, the rotation lemma shows that every denominator keeps its initial value, so the new point also has positive denominators. Plane rotations generate the special orthogonal group, which acts transitively on each sphere of positive radius in dimension at least two. Composing such rotations gives the same values at every point of the product of spheres for this t.

Positivity persists on a small interval of t with the unit directions fixed. For any t in that interval, place each vector on its first coordinate axis in every one of the 2^m possible choices of signs. All these specializations of Fᵢ have the same value. Averaging over signs removes odd powers of every square root separately. Substitution of ‖vⱼ‖²=aⱼt+bⱼ gives a polynomial in t which agrees on the entire product of spheres above the interval. For each fixed set of unit directions, both sides are real analytic in the common interval of positive radii; equality there extends to that interval in full. Continuity covers any included endpoint where a radius vanishes. The sign average uses rational operations, giving the coefficient assertion.

For a positive definite quadratic form in a block of variables one can first complete the square and change coordinates. The rational-coefficient conclusion still holds for rational data: to compute the sign average, specialize each translated block to a fixed nonzero rational vector times its required real scale, whose square is a rational affine function of t.

For the simultaneous representations of p and p+1, the result excludes a finite family of positive polynomial identities on at least a constant times X/(log X)^(3/2) primes up to X. Apply the univariate square-class argument in quadratic-coordinate-rigidity.md after taking the common coefficient denominator M of all reduced polynomials. The shifted-form prime theorem there provides hard primes where p+1 is primitively represented, p≡1 at the odd part of M, and p is a unit square at the full modulus. Each such p is a sum of two squares as well. Unlike the single binary parametrization, this simultaneous-family conclusion claims the obstruction for identities only; a nonidentical polynomial can hold on a subvariety of the simultaneous family.

AngularRigidity.lean verifies the evaluation and positivity argument for an arbitrary finite collection of cleared Laurent polynomials Bᵢ=z^dᵢ fᵢ, assuming the rational equality wherever all Bᵢ are nonzero. The Fourier symmetry, extension from the arc, sphere action and sign averaging are written proofs. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The general strict three-unit-fraction problem remains open here.
