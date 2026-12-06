# The upper envelope and limit set of the middle denominator

Let p ≡ 1 modulo 24 be prime and let 0<x<y<z satisfy 4/p=1/x+1/y+1/z. Then

    y ≤ p(p+3)/6 − (p/3)(√(5(p+23))−10).

Equality occurs precisely at prime values p=720h²−23 with h≥1, and each such p has exactly one equality triple. With a=6h−1 and b=6h+1 it is

    (5ab, 20ph a, 20ph b).

For example, at p=2857 the middle denominator attains 1257080, with x=715 and z=1485640. Infinitude of prime values of the quadratic is not assumed.

As p varies, the exact set of accumulation points of y/p² is [0,1/14] ∪ [1/12,1/6]. The second-order behavior at the upper endpoint is discrete. Write E=(p(p+3)/6−y)/p^(3/2). Every finite subsequential limit of E equals δ√D/6 for an even δ≥2 and positive D ≡ 5 modulo 6 with 3 not dividing δ. In particular √5/3 is a subsequential limit if and only if 720h²−23 is prime for infinitely many h. The leading constant 1/6 in the envelope is unconditional.

## Upper bound and equality

Put s=4x−p. Positivity gives s>0, and s ≡ 3 modulo 4. In reduced terms write y/z=a/b, with 0<a<b. The equation gives

    y = (px/s)(1+a/b).

Also ab divides px and s divides a+b, by the reduced-ratio criterion in ReducedRatios.lean (use x<p/2 from PrimeRange.lean). If s≥7 then y<2px/s=p(p+s)/(2s)≤p(p+7)/14.

Suppose s=3 and p divides ab. As ab≤px with x<p/2, only b can be divisible by p and a≤x. Thus a/b≤x/p<1/3 and y≤p(p+3)/9. This same coarse bound holds in the s≥7 case. For hard primes p≥73 it is strictly below the displayed envelope, since (p+63)²>180(p+23).

In the remaining case ab divides x. Put D=x/(ab) and δ=b−a. We have x ≡ 1 modulo 6 and 3 divides a+b, so a,b are odd and have opposite nonzero residues modulo 3. Consequently D ≡ 5 modulo 6 and δ is positive even with 3 not dividing δ. Let U=3(p(p+3)/6−y)/p. Here U=Daδ is a positive integer. Put m=Dδ²≥20. From p+3=4Da(a+δ),

    4U(U+m)=m(p+3),      p+3−4U=4Da²>0.

It follows that 4(U²+20U)−20(p+3)=(m−20)4Da²≥0. Taking the positive square root gives the envelope. Equality forces m=20, hence D=5 and δ=2. Now 3 divides 2a+2, and a odd gives a=6h−1. Substitution gives the stated p and triple. Conversely substituting these denominators gives the strict identity for every h≥1, even without primality. This also proves uniqueness at equality for prime p.

## Attainable normalized values

For fixed s, y/p² differs from (1+a/b)/(4s) by at most 1/(2p). Conversely every ratio α in [0,1] is a limit of a/b at that s. Choose arbitrarily large primes a coprime to 6s. For 0<α<1 take b near a/α subject to b ≡ −a modulo s, b coprime to 6 and a not dividing b. CRT permits a progression of bounded spacing (depending on s); two consecutive choices in that progression cannot both be multiples of the large prime a. The endpoints follow by closure. Now a,b are coprime, ab is coprime to 6s and p ≡ −s modulo 4ab is compatible with p ≡ 1 modulo 24. By Dirichlet there are arbitrarily large primes in the resulting progression. For x=(p+s)/4, ab divides x and s divides a+b, so the reduced-ratio criterion gives the strict triple. Thus each interval [1/(4s),1/(2s)] occurs in full as a limit set. If s grows without bound then y/p² tends to zero. The intervals for s=7,11,15,... overlap and those for s=3 and 7 are disjoint, giving the claimed union.

## How rare is the second-order edge?

Along any sequence with bounded E and p tending to infinity, the coarse cases are eventually excluded. Then U=3E√p, and m=4U²/(p+3−4U) stays bounded. Passing to fixed D and δ gives U/√p tending to δ√D/2, as claimed. The least possible m is 20 and the positive integers above 20 are separated from it. Hence a sequence approaching the least second-order constant must eventually be in the equality family.

More quantitatively, among primes in [X,2X], the number admitting a triple with E≤F is O(√X F log(2F)) for 1≤F≤c√X with a sufficiently small absolute c. In that range the coarse cases are excluded, U≤3F√(2X) and m=O(F²). For each δ≪F and D≪(F/δ)² there are O(√(X/D)) positive choices of a from p+3=4Da(a+δ). Summing over D and δ proves the estimate without using primality. Taking F=√X/(log X)^(2+ε) shows that for density one among hard primes the gap below p(p+3)/6 exceeds a constant times p²/(log p)^(2+ε), for each fixed ε>0. This last assertion is about all available triples at those primes.

MiddleEnvelope.lean checks the universal inequality in its squared integer form, the equality criterion in the small-shift row and the equality-family triples. The limit-set and counting arguments above are written proofs. An independent enumeration using (sy−px)(sz−px)=(px)² checked all 2363 strict triples across the 76 hard primes up to 5000 and found exactly the equality triple at 2857. Toolchain: Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. General existence at all hard primes remains open here.
