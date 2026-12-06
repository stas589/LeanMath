# Which squarefree parts occur in strict prime-input triples?

Let p≡1 modulo 24 be prime. A direct triple has two denominators divisible by p; an inverse triple has just one. Let D be the squarefree part of xyz in the direct case and of xyz/p in the inverse case. Below D is always positive and squarefree.

**Simultaneous square classes.** For every A>0 there is c_A>0 with the following property. Put U=log log X. Apart from O_A(X/(log X)^A) primes in [X,2X], every hard prime p has strict solutions for *every* D≤c_A U under the following rules:

- Direct triples occur for each such D.
- Inverse triples occur exactly for those D with (D/p)=−1.

In each admissible class and type there are at least c U²/D distinct first denominators, where c>0 is absolute and X is sufficiently large in terms of A. Each has a prime shift s=4x−p between exp((log X)^(1/4)) and exp((log X)^(1/2)). For an individual D in this range the exceptional count is at most O(X exp(−c' U²/D)) for an absolute c'>0.

The pointwise version fails. At p=3361 neither 1 nor its least quadratic nonresidue 11 occurs as D in either type. Its 15 strict triples have direct classes {5,29} and inverse classes {13,17,26,29,51,55,79,101,113,173}. Thus restricting the squarefree part to the least nonresidue and the trivial class would lose this prime altogether.

## Recovering the squarefree class

Put s=4x−p for a strict triple. Then 3≤s<p, x<p/2 and gcd(px,s)=1. The factorization (sy−px)(sz−px)=(px)² gives the following two descriptions.

For a direct triple write y=pA, z=pB. Then (sA−x)(sB−x)=x². Both factors are positive and in increasing order; they have the same squarefree part. Write them as Da², Db² with a<b. Thus x=Dab, and s divides a+b because sA=Da(a+b) and gcd(s,Da)=1. Writing c=(a+b)/s gives the triple (Dab,pDac,pDbc).

For an inverse triple only z is divisible by p, as shown in largest-denominator.md. Thus d=sy−px is prime to p and divides x². Write d=Da² and x²/d=Db², so x=Dab. Now sy=Da(pb+a), giving c=(pb+a)/s and the triple (Dab,Dac,pDbc). The character transfer in UpperLargest.lean gives (d/p)=−1, hence (D/p)=−1.

In these descriptions xyz=D(pDabc)² and xyz=pD(Dabc)² respectively, proving that the recovered D is exactly the invariant in the statement. Conversely the displayed divisibilities and shift equation construct the triples when 0<s<p and the direct indices satisfy a<b. Both reconstructions, strict ordering and product identities are verified in SquareClasses.lean. In the direct branch the exact parameter n=ab lies in the short interval p/(4D)<n≤(p+1)/(4D−1), since s divides a+b≤ab+1.

For the counterexample, one exhaustive check tested x from floor(p/4)+1 to floor((p−1)/2) and all y in max(x+1,floor(px/s)+1) through floor(2px/s). Retain integral z=pxy/(sy−px)>y; this interval contains every strict solution. Each retained product was checked against its square class by an integer square root. A second check tested both orientations of the divisors a of n with x=Dn in that range and s dividing a+b or pb+a. At p=601 even its least nonresidue 7 is absent in both types; 16 triples exist. At p=3361 an example is (841,942210,91836266490) in inverse class 29. Both examples concern failure of a square-class restriction.

## A sieve with growing parameters

Write T=log X and take B=floor(T^(1/4)), Z=exp(T^(1/4)), Y=exp(T^(1/2)). For one D≤U fix the modulus L=lcm(24,4D,8D,...,4DB). Its logarithm is O(B log B+log D)=o(T). Work in a reduced class h modulo L with h≡1 modulo 24. Every prime being counted lies in such a reduced class for large X. For the inverse branch restrict to (D/p)=−1, which is constant on the class by reciprocity.

For each integer 1≤a≤B and prime Z<s≤Y with s≡−h modulo 4Da, select the following residues for p modulo s:

- Direct: p≡−4Da².
- Inverse: p²≡−4Da².

In the inverse case there are two roots. Indeed the quadratic character of discriminant associated to −D has period dividing 4D, is odd, and at h has value (−D/p)=(D/p)=−1. It therefore takes value +1 at s≡−h modulo 4D. For each fixed prime s the selected residues from different a are distinct in each branch: s>2B, so a²=b² modulo s forces a=b within the chosen range. All selected residues are units.

A hit makes x=(p+s)/4 a multiple of Da. Set b=x/(Da). Uniformly in the stated ranges b>a and s<p when X is large. In the direct case s divides a+b, by multiplying by 4Da and using 4Dab=p+s. In the inverse case the same multiplication gives s dividing pb+a. These are precisely the reconstructions above, with x<p and p dividing only the indicated denominators (in the inverse case sc≡a modulo p). Different hit primes s give distinct first denominators.

Let ω(s) count the selected residues at s and set λ=Σ ω(s)/s. The Siegel–Walfisz theorem and partial summation, uniformly for the moduli 4Da≤4UB, give

    Σ_{Z<s≤Y, s≡−h (mod 4Da)} 1/s = (U/4)/φ(4Da) + O(T^(-3)).

Here log log Y−log log Z=U/4, and 4UB is bounded by a fixed power of log Z. The error follows by taking a sufficiently large fixed logarithmic saving in Siegel–Walfisz. Consequently λ≥U²/(128D) for large X in either branch: sum over a≤B and use φ(4Da)≤4Da and the harmonic sum. Primes may be retained in increasing order only until λ first exceeds U²/(256D). The retained λ lies between this value and this value plus 1, since ω(s)≤2B<s. This truncation is performed separately for each h and branch.

Here are counting details with the growing modulus. For integers n in the given class let W count its hits among retained primes. The weight 2^(−W) is the product over these primes of 1−I_s(n)/2, with I_s the hit indicator. Truncate its inclusion-exclusion expansion after an even R within 2 of 20U². This gives an upper bound by Bonferroni (equivalently, independently retain each hit with probability 1/2 and bound the probability that none survives). By the Chinese remainder theorem, for a subset J the intersection count equals (X/L)∏_{s∈J}ω(s)/s plus O(∏_{s∈J}ω(s)). All rounding errors through R are bounded by (1+2BY)^(R+1) per class. Even after summing over at most L classes this is exp(o(T)), uniformly for D≤U.

The truncated main term, divided by X/L, is at most exp(−λ/2)+(λ/2)^(R+1)/(R+1)!, by the corresponding independent Bernoulli calculation. The factorial term is O(exp(−2λ)), since R≥20U² and λ≤U²/256+1. Counting integers with W<λ/4 costs a further factor at most 2^(λ/4), leaving O(X exp(−c' U²/D)) after summing over h. The rounded errors multiplied by this factor are still exp(o(T)) and are absorbed. This upper bound for integers in the indicated classes also bounds the exceptional primes. It gives the claimed multiplicity. Finally choose c_A≤1 small enough that c'/c_A>A+2 and sum over at most U squarefree D and both branches.

The sieve and the necessity of the square classes are written proofs. The theorem leaves individual exceptions, including the two explicit failures above. It does not settle existence for every hard prime.
