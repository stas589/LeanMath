# When the two prime-input constructions have a common reduced ratio

Let p≡1 modulo 24 be prime. In a strict solution, take the pair of denominators having the same divisibility status at p and reduce their ratio to coprime a:b with a<b. Call the solution direct when two denominators are multiples of p, inverse when only one is. The sets of ratios of these two types intersect **if and only if p+1 has a prime factor congruent to 3 modulo 4**. This describes overlap between constructions. A prime with disjoint sets can have solutions of both types.

More precisely, for a fixed free ratio (p∤ab), put s=a+b and m=4ab. The two types both occur exactly when

    p ≡ −s (mod m),                 s² ≡ 1 (mod m).

Each type then contributes exactly one triple at this ratio. All coprime pairs satisfying the second congruence have a simple enumeration: for each v≥1, start at (0,1) and repeatedly replace (a,b) by (b,(4v−2)b−a). Keep positive pairs with a<b. The first generation gives the integral ratios 1:(4v−2); the chain v=1 gives consecutive integers. For example (35,204) on the chain v=2 gives the joint class p≡−239 modulo 28560.

## Rigidity of the divisor tests

The explicit constructions behind ratio_classes in ReducedRatios.lean correspond to divisors t and u of s with p≡−t modulo m and pu≡−1 modulo m, respectively. In the first case let k=s/t, n=(p+t)/m; the triple before sorting is (abn,pkan,pkbn). In the second case let k=s/u, n=(1+pu)/m; it is (pabn,kan,kbn). The selected pair in each construction is the one with ratio a:b. For the converse directly take the two p-multiples as pga,pgb in a direct triple. The remaining w satisfies (4w−p)gab=ws, implying ab divides w since gcd(ab,s)=1. With w=abn, one gets (4abn−p)g=ns. Since p∤w, the positive factor 4abn−p is coprime to n, hence divides s. In the inverse case write the two p-free denominators as ga,gb and the remaining one as pw. Then (4w−1)gab=pws, whence ab divides w since p∤ab. With w=abn and gcd(4abn−1,n)=1, we get 4abn−1 dividing ps. It exceeds s since 4ab−1>s. It must therefore be p times a divisor u of s. This recovers the inverse construction, including when p divides s. In the direct branch the reduced pair is indeed free because ab divides w<p (the first-denominator bound). In either branch the divisor is unique since 0<t,u≤s<m and multiplication by p is invertible modulo m.

Simultaneous hits imply tu≡1 modulo m. Also t,u≡3 modulo 4, so tu=1+4abv with v positive. Set k=s²/(tu), a positive integer. Then

    a²+b²=k+Kab,                   K=4kv−2 ≥ k.

Here is the descent. If a>0 and b>Ka then k=a²+b(b−Ka)≥b, whereas b>Ka≥k. Thus c=Ka−b≥0. Since bc=a²−k<a² and b≥a, we have c<a. The pair (c,a) satisfies the same quadratic equation and has the same gcd. Iteration terminates at (0,r) with r²=k. Coprimality gives r=1, hence k=1. Thus tu=s² and both divisors must equal s. This descent and divisor conclusion are formally verified in PairedRatios.lean. Reversing the descent gives precisely the recurrence in the statement. Conversely the recurrence preserves the quadratic identity with k=1 and preserves gcd. Its positive terms increase strictly since 4v−2≥2 and the initial pair is (0,1). The two congruences now supply both triples.

## Which primes have any overlap?

In a direct triple at a common ratio the free product ab is a quadratic nonresidue modulo p, by ratio_nonresidue in ReducedRatios.lean applied to the last two denominators (the first is p-free). Thus some prime q dividing ab has (q/p)=−1. It is odd since p≡1 modulo 8, and (p/q)=−1 by reciprocity. But p²≡s²≡1 modulo 4ab, so p≡±1 modulo q. The negative character forces p≡−1 modulo q and q≡3 modulo 4. In particular q divides p+1.

Conversely, for such a prime q put b=(p+1)/q. It is even and exceeds 1. Then p+(b+1)=b(q+1) is divisible by 4b. Also b≡2 modulo 4 since p≡1 modulo 8, so (1+b)²≡1 modulo 4b. Apply the two congruences at a=1. This recovers the integral construction in IntegralRatioPairs.lean and proves its necessity for the existence of *any* common ratio, integral or otherwise.

Independent checks tested all coprime pairs 1≤a<b≤500 by listing all candidate divisors and taking modular inverses: exactly 375 pairs had overlapping classes with t≡3 modulo 4, all with t=u=s and all on the predicted chains. A separate exhaustive enumeration of ordered triples for all 30 hard primes below 2000 found common ratios at precisely the 10 inputs predicted by factoring p+1. The gcd descent is formalized; its application to strict triples and the global overlap criterion are written proofs. Pointwise existence at every hard prime remains open.
