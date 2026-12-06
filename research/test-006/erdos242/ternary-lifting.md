# Lifting fixed-denominator divisor tests and the extreme ternary obstruction

Keep the integer x fixed. Say the test passes at modulus t if some divisor d of x² satisfies t | x+d or t | 1+4d. At an actual shift s=4x−p with p prime and 2<s<p, passing at s is equivalent to a strict solution with first denominator x. Passing at a proper divisor of s is an auxiliary test on the same x.

## Lifting through an entire modulus

Let m | t, m>0, gcd(4x,m)=1. Suppose a prime q=1+th satisfies gcd(h,m)=1 and q^v | x with 2v+1≥m. Then the test passes at tm if and only if it passes at t. Each of the two branches lifts separately.

Write x=q^v z. A divisor of x² can be split into a power of q (at most 2v) and a divisor d of z², even if q still divides z. Modulo t the power can be discarded. For any affine test t | u+cd with c invertible modulo m, write u+cd=tk. For 0≤i<m we have

    u+c d q^i ≡ t(k+cdhi)   (mod tm),

because m divides t. The coefficient cdh is a unit modulo m. Choose i to make the right-hand side zero. The adjusted divisor d q^i still divides x². The reverse implication is divisibility. The Lean theorem pass_iff implements both branches.

For s=3^k it therefore suffices to have, for each 1≤i<k, a prime factor q of x with 3^i exactly dividing q−1. Under this condition the full test reduces to the test modulo 3. For p≡1 (mod 24) and s an odd power of 3, x≡1 (mod 3). The base test passes exactly when x has a prime factor ≡2 modulo 3: such a factor supplies the second branch, and without one every divisor of x² is 1 modulo 3. Theorem prime_tower checks the reduction for the strict equation.

## The largest possible exceptional multisets

Suppose x is coprime to 3, k≥2, and the test passes modulo 3^(k−1) but fails modulo 3^k. Put r=3^(k−1). At most r−1 prime factors of x, counted with multiplicity, can differ from 1 modulo 3^k. If equality holds, the complete list of those r−1 residues consists of u copies of g and v copies of its inverse, where

    u+v=r−1,      g^(2v+1)=−4   (mod 3^k).

Here g generates the group of units modulo 3^k. Conversely every such list, with arbitrary additional prime factors ≡1, gives exactly this first failure level. In particular 4x≡1 (mod 3^k) at equality. When s=3^k is the actual shift of a hard prime p, this implies p≡1 (mod s). If p is in any other class, there are at most r−2 nonidentity factors at a first failure.

To prove this, let S consist of the residues of divisors of x. Failure says S is disjoint from −S and S·S omits −1/4. The group is cyclic of order 2r. Indeed 4 has order r by the identity v₃(4^(3^j)−1)=j+1 (induction by cubing), and −4 has order 2r. The stabilizer of S cannot contain −1. Any nontrivial remaining subgroup contains the unique subgroup of order three, the kernel of reduction modulo 3^(k−1). If the stabilizer contained this kernel, S would be a full inverse image and either lower-modulus witness would lift to one modulo 3^k. Thus the stabilizer is trivial. The growth lemma in DivisorPeriods.lean gives the stated bound because |S|≤r and each nonidentity factor increases its size.

At equality, every step increases the size by exactly one, in every ordering. Any two nonidentity factors a,b must then satisfy |{1,a,b,ab}|=3, implying a=b or a=b⁻¹. So the exponents of all divisor residues form the interval [−v,u] in powers of one element g. The order of g exceeds r; otherwise S would either have fewer than r elements or be an entire nontrivial subgroup and have a period. Hence g generates the group. The products S·S have exponents [−2v,2u] and omit exactly the residue g^(−2v−1). Matching this to −1/4 gives the equation above. Also x≡g^(u−v)=g^r g^(−2v−1)=1/4. In reverse, the interval of r exponents is disjoint from its translate by r and its product interval omits the required target. Modulo 3^(k−1) the generator has order 2r/3, so the same interval maps onto the whole group.

There are exactly 3^(k−2) extremal multisets of nonidentity residues. For each v in [0,r−1] with 3 not dividing 2v+1, the displayed equation has a unique generator solution since −4 is itself a generator. The choices pair under swapping g with its inverse and v with u. There is no fixed point, since at u=v the exponent 2v+1 is r. This counts residue patterns; it does not assert prime p for every pattern.

At k=3 the lists are {2,2,2,14,14,14,14,14}, {5,5,11,11,11,11,11,11}, and eight copies of 23. The middle one occurs at a hard prime:

    p=177156073,   x=(p+27)/4=44289025=5²·11⁶.

The divisor 11 works modulo 9. There is no strict solution at this x. Lean checks the primality, the lower test and the fixed-denominator rejection in extremal_27. The general extremal characterization is proved above in writing.

The powers of three alone cannot cover all hard primes: for example p=73 allows only the admissible ternary shifts 3 and 27 below p; their denominators 19 and 25 both fail the exact divisor tests. There is a strict solution with x=20 at shift 7. The bounds above describe a fixed x and leave global coverage open.
