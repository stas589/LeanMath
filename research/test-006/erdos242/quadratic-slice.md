# Which three-term polynomial identities genuinely use the parameter in t²+c?

Let c>0 and P=t²+c. Suppose three real polynomials give an identity 4/P=1/A+1/B+1/C and are all positive somewhere on the real line. Either they are all even polynomials, hence polynomials in P, or after a permutation they have exactly the following form, with λ>0 and u≠0:

    A=(P+λ(P+2ut+2u²))/4,
    B=(P+(P−2ut+2u²)/λ)/4,
    r=u²(c+u²),       C=PAB/r.

Conversely every such choice gives a positive identity for every real t. The two quadratics have opposite nonzero linear terms. When c and the original polynomial coefficients are rational, λ and u are rational too.

At c=9, u=1, λ=1/13 the formula gives a strict integral decomposition for every t=520j+8, j≥0. At its first prime value P=73 the triple is (20,210,30660). This theorem includes all integer inputs on the stated quadratic progression and makes no assumption about infinitely many prime values. There is also a pointwise obstruction: at P=1609=40²+9 none of its 27 strict triples lies on any non-even rational polynomial identity for this slice.

## Classification

As P>0 throughout the real line, positivity propagates from one point to all real t. Indeed each positive denominator exceeds P/4; thus their common positivity set is both open and closed. At infinity at least one denominator has degree at most two, since otherwise the three terms P/A,P/B,P/C all tend to zero. Call this denominator A. Its lower bound P/4 makes it a quadratic with no real roots. Put T=4A−P>0. Clearing fractions gives

    (TB−PA)(TC−PA)=(PA)².

Both factors on the left are positive. If A is proportional to P, unique factorization over R[t] shows that TB and TC are polynomials in P, and B,C are even. Otherwise P and A are distinct irreducible real quadratics, so TB−PA=h P^i A^j with h>0 and i,j∈{0,1,2}; the other factor has complementary exponents and coefficient 1/h. In particular at any complex root z of T,

    P(z)²/4 + (h/4^j) P(z)^(i+j) = 0,       P(z)≠0.

If A is even, both TB and TC are even by factorization, so B,C are even as well. If A is not even, T is a strictly positive quadratic with a nonzero linear term. Its nonreal roots have nonzero real part. Therefore P(z) is not real. The equation excludes i+j=2 by positivity and excludes i+j=1,3 because those would make P(z) real. Interchanging B,C leaves only i=j=0. Thus TB−PA=r>0 is constant, and

    4AB−P(A+B)=r,        C=PAB/r,        (4A−P)(4B−P)=P²+4r.

At a root z=−u+iv of T, P(z) is purely imaginary, so v²=c+u² and r=u²v². Its real part −u is nonzero. The positive quadratic T has the form λ(P+2ut+2u²). Dividing P²+4r by T gives (P−2ut+2u²)/λ, which proves the list. Positivity of its factors follows by completing the square. For rational input coefficients, read λ and 2λu from the quadratic and linear coefficients of T.

## Integral interpolation

At an integer t, with positive integer c and any strict integer triple, try each choice of two denominators A,B. Compute r=4AB−P(A+B)=PAB/C, a positive integer. This pair belongs to a non-even rational polynomial identity if and only if

    r=u²(c+u²) for a positive integer u.

Necessity follows because a rational root of the monic integer polynomial u⁴+cu²−r is integral. For sufficiency take λ=(4A−P)/(P+2ut+2u²)>0. The product identity recovers B and then C. Integer values persist on a progression of t obtained by clearing coefficient denominators. Strictness can fail only at finitely many parameter values because the three polynomials are distinct. The finite check reduces to two integer square-root tests.

The independent enumerations for t=40 ran over the divisors of (Px)² at every possible first denominator x, and directly over all y in Px/(4x−P)<y<2Px/(4x−P) with y>x, respectively. They agreed on the complete list of 27 strict triples for 1609. Trying the three pairs in every triple gave zero interpolations. The program also found zero among all 65 triples of 10009=100²+9. At 73 it found one pair among seven triples. See quadratic_slice.py.

## No finite polynomial cover on the full hard integer slice

Fix a positive integer c for which t²+c≡1 modulo 24 is possible. For every finite list of triples of rational polynomials in t there is a progression of t on which every sufficiently large P=t²+c is hard and all the recipes fail to give positive integral decompositions. The progression has no fixed prime divisor of P. This is unconditional for integer inputs; prime values on an arbitrary quadratic progression are a separate question.

First consider a non-even identity from the classification. If it ever gives integer values then r is a positive integer. At an odd integer N=P coprime to r, integrality requires r|AB. Write A=ga, B=gb in lowest ratio. The equation r=4AB−N(A+B) shows N is coprime to AB. Set k=r/g=4gab−N(a+b). Then k is coprime to ab and divides gab, hence k|g. Write g=mk. The equation k(4mab−1)=N(a+b) and coprimality with N give F=(a+b)/k integral and NF+1=4mab. The Jacobi sign lemma for this normalized type gives (−ab/N)=−1; its elementary reciprocity proof is in odd-power-ratios.md and RatioSign.lean. Since r≡4g²ab modulo N, for N≡1 modulo 4 we obtain (r/N)=−1. This condition also holds for composite N under the stated coprimality.

Let M be a multiple of 24, of 8r for every integral excess on the list, and of a common coefficient denominator of all even recipes after writing them as polynomials in P. Choose t modulo M for which N is a unit square modulo M and N≡1 modulo 24. At 2 and 3 first take any t giving the required hard class. At 2 the congruence N≡1 modulo 8 implies squareness at every higher power. At 3 a unit square lifts from modulo 3. At each prime q≥5 dividing M with q|c take t≡1 modulo q. At each remaining q choose h≠0 with h²≠−c modulo q; at most two nonzero choices are excluded. Put s=(h+c/h)/2 and t=(h−c/h)/2 modulo q. Then N≡s² with s≠0. Squareness of such a unit lifts to each odd prime power for any lift of t. CRT completes the construction.

For these N quadratic reciprocity gives (r/N)=1 for each fixed r, excluding the non-even list. An even identity integral at one such N would be positive and integer-valued for all sufficiently large integers in that primitive square residue class, contrary to the classical polynomial square-class obstruction recalled before Proposition 1.9 of Elsholtz and Tao, arXiv:1107.1010. Nonidentities have at most finitely many accidental parameter values after clearing denominators (an identically zero denominator gives no solutions). Finally no prime dividing M divides these N; at any other prime varying t runs over every residue, and t²+c cannot vanish at all residues. Thus the progression is prime-admissible.

QuadraticSlice.lean verifies the factor formula, the Jacobi-sign deduction from normalized data and the strict family t=520j+8. The classification and prime-admissible avoidance theorem are written proofs. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. General existence remains open here.
