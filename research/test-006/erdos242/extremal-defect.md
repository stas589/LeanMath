# Sharp maxima at prescribed least quadratic nonresidues

Let p≡1 modulo 24 be prime, let l be its least positive quadratic nonresidue, and let M(p) be the largest last denominator of a strict three-term decomposition of 4/p, or zero when none exists. The bound proved in UpperLargest.lean is sharp at p exactly when

    p ≡ −3 (mod 4l).

In that case there is a unique maximizing ordered triple. With a=(p+3)/(4l), it is

    x=la,   y=l(pa+1)/3,   z=pay,   48l M(p)=p(p+3)[p(p+3)+4l].

For every prime l≡5 modulo 6 the equality set has positive relative density among hard primes. Conditional on the least nonresidue being l, its relative density is exactly 2/(l−1). For prime l≡1 modulo 6 the equality set is empty. In particular unbounded least nonresidues really do occur as the smallest attainable defect of a strict solution, and no finite list of defect values can provide solutions even for all the primes in these explicit solvable families.

## Necessity and sufficiency

For each solution put t=4x−p and d=ty−px. The defect identity and character transfer in UpperLargest.lean give 3≤t<p, d≥l, and

    z=(p+t)²p²/(16td)+(p+t)p/(4t).

At fixed d this is strictly decreasing on 0<t<p: the varying part of (p+t)²/t is p²/t+t, with negative derivative; the second summand also decreases strictly. At fixed t it strictly decreases in d. Thus equality forces t=3 and d=l. The least nonresidue is prime by multiplicativity and is at least 5. As l<p and d divides x² in the branch p∤d, we get l dividing x, hence the proposed congruence.

Conversely, p≡−3 modulo 4l implies (−3/l)=(p/l)=(l/p)=−1, so l≡2 modulo 3 by quadratic reciprocity. Now x≡1 modulo 3 forces a≡2 modulo 3. Consequently pa+1 is divisible by 3. The displayed triple is strict, solves the equation and attains equality by the polynomial identity in ExtremalDefect.lean (write l=3u+2 and a=3v+2). The values of t,d determine x,y,z uniquely. The Lean construction even allows composite values of p and l; the characterization of maxima uses the prime hypotheses above.

## Frequencies and size along primes

Conditional on p≡1 modulo 24, the least nonresidue equals a particular prime l≥5 exactly when each prime q between 5 and l−1 is a residue and l is a nonresidue (apart from the finitely many p≤l). Reciprocity turns these into independent half-density conditions on p modulo the individual primes by the Chinese remainder theorem and the prime number theorem in fixed progressions. Among the (l−1)/2 allowed classes at l, precisely the class −3 works when l≡5 modulo 6. This proves the claimed density. In the limiting law of quartic-denominators.md every 1/(48l) for such l is therefore an actual atom. The density computed here is a lower bound for its mass because other primes could yield the same limiting value.

More quantitatively one can choose an unbounded sequence of primes p where the formula holds and l is of order log p. For each prime l≡5 modulo 6 impose p≡1 modulo B=24 times the product of primes q with 5≤q<l, and p≡−3 modulo l. The class modulo Bl is reduced. Linnik's theorem gives a prime p at most C(Bl)^L for absolute constants C,L. The prime number theorem gives log B~l, while p≥B+1 since p≡1 modulo B. Thus log p is bounded above and below by constant multiples of l. Along this sequence M(p) is of order p⁴/log p and every strict solution has defect at least a constant multiple of log p. The same p has the explicit triple displayed above. This is a restriction on defect-based searches and supplies no general upper bound on the defect needed at other primes.

As checks, the first examples for l=5,11,17,23 were p=97,1009,8089,130729 in a sieve through 200000. Exhaustive strict-triple enumeration on all 18 hard primes below 1200 recovered equality at precisely the 6 predicted inputs. The CRT and Linnik arguments are written proofs; the construction was checked offline with Lean 4.36.0.
