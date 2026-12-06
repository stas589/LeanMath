# Square-root gaps at interior rational first-denominator slopes

Let p≡1 modulo 24 be prime, and suppose 0<x<y<z and 4/p=1/x+1/y+1/z. At the interior slope 1/3 there is a uniform, attained inequality. Write i=3x−p. Then

    11p ≤ 180i²−68i+3.

Equivalently (90i−17)²≥495p+154. In particular a whole interval of first denominators around p/3 is forbidden at every hard prime, of width of order √p. Both sides of the gap attain equality: (p,x,y,z)=(3121,1045,3080,36528184) has i=14, and (228577,76153,228932,195927975628) has i=−118. No infinitude of prime values of a quadratic is assumed.

More generally, fix coprime 0<u<v and put w=u+v, α=w/(4v). There is c(u,v)>0 such that, for all sufficiently large hard primes, all strict solutions with |x−αp|<c(u,v)√p belong to the following finite list of affine constructions:

- One p-multiple: choose c dividing w, put r=w/c and require g=(pr+1)/(4uv) integral. Then (x,y,z)=(guc,gvc,pguv). The signed offset 4vx−wp equals c.
- Two p-multiples: this is possible only if u=1 and v=4A−1 for a positive integer A. Choose h dividing A², with B=(ph+A)/(4A−1) integral. Then (x,y,z)=(AB/h,pA,pB), with 4vx−wp=4A²/h.

In the second row h|AB follows from h|A² and (4A−1)AB≡A² modulo h, or directly from multiplying ph+A+B=4AB by A and reducing modulo h. In either row the triples are strict for all sufficiently large primes satisfying the integrality test. All listed offsets are positive constants. For example the strip is empty at α=3/8 for large hard primes. At α=7/20 its only eventual family has (u,v,c)=(2,5,1) and p≡17 modulo 40.

These formulas give an exact test for whether the strip contains solutions at infinitely many hard primes. In the first row test the divisors r of w for r≡−1 modulo gcd(24,4uv). Such an r is odd and coprime to 4uv; the progression pr≡−1 modulo 4uv is then compatible with p≡1 modulo 24. In the second row, when its slope condition holds, test the divisors h of A² for h≡−A modulo gcd(24,4A−1). Here h and A are both units modulo 4A−1. Every successful test gives a reduced progression and hence a positive relative density of primes by the prime number theorem in fixed progressions. If neither row passes, the entire strip is empty for all sufficiently large hard primes.

## The tangent inequality

In the one-multiple case use the normalization from large-gcd.md: x=gac, y=gbc, z=pgab with pairwise coprime a,b,c, a<b and 4gabc=p(a+b)+c. Put

    k=4vx−wp,     l=4uy−wp,     L=vk+ul,     Δ=va−ub.

Straight expansion gives

    (a+b)L=c[w²+4gΔ²],       pL+kl=4uvgc²,       k−l=4gcΔ.

In particular L is a positive integer. If Δ≠0 the last two identities, g≥1 and Δ²≥1 give

    4p ≤ uv(k−l)²−4kl.

These integral inequalities are checked in RationalGaps.lean. Thus with H=max(|k|,|l|), any such unaligned solution has p≤(uv+1)H². If Δ=0, coprimality gives a=u, b=v, and the original normalized equation gives the first row of the list.

To pass to the first coordinate alone it suffices to treat |k|≤up/2. Then s=4x−p=(up+k)/v≥up/(2v). The unit-fraction equation implies y<2px/s≤2vp/u since x<p/2. Put F=4xy−p(x+y)=pxy/z. In the one-multiple case F=(x+y)/r, where r=(4z/p−1)/p=(a+b)/c≥3. In the two-multiple case write y=pA, z=pB; then F=pA²/h, with h=AB/x a positive integer (see height-factors.md), and A<2v/u. Either way 0<F≤4v²p/u². Expansion, valid for both types, gives

    (up+k)l=4uvF−vkp.

Consequently |l|≤32v³/u²+(2v/u)|k|. If p grows and |k| is below a sufficiently small fixed multiple of √p, the preceding square bound rules out Δ≠0 in the one-multiple case. In the two-multiple case l=p(4uA−w) must vanish under the same restriction. This forces u=1, v=4A−1. The identities ph+A+B=4AB and xh=AB then give exactly the second row. Conversely its integrality conditions imply the cleared equation; in particular AB/h is integral since A+B≡4AB mod h gives AB≡A(4AB−A)≡0 mod h. This proves the claimed strip classification.

## The attained inequality at one third

For a one-multiple triple put u=1,v=3, i=3x−p, j=y−p, t=3i+j and r=(a+b)/c=(4gab−1)/p. The tangent identities give t≥1,

    rt−4=g(3a−b)²,        p(rt−4)=12ri²−4rit−8i+3t.

Here r≡3 modulo 4. There is no alignment 3a=b: it would make rt=4 impossible. Thus rt>4. If r≡3 modulo 8, the identity 4gab=pr+1 forces g,a,b odd, so 3a−b is even and t≡0 modulo 4. If r=7 and t=1, the first identity forces g=3, giving x,y divisible by 3. But t=9x+y−4p≡2 modulo 3, a contradiction. It follows that one of these three bands applies:

    t=1, r≥15;         t≥2, r≥7;         t≥4, r=3.

For clarity set A₀=3(4i−1)², B₀=A₀+132i². From the displayed equation,

    (180i²−68i+3−11p)(rt−4)=(r−15)A₀+(t−1)(rB₀−33).

Since i is a nonzero integer, the right side increases strictly in each coordinate for t≥1,r≥3. In the three bands its minima occur at (r,t)=(15,1),(7,2),(3,4), with respective values 0, 876i²+24i−36, 1044i²+72i−108. The latter two are positive for |i|≥1. This proves the bound, with equality exactly at r=15,t=1 in this branch. The arithmetic bound on the three bands is checked in Lean. At equality g=11, |3a−b|=1 and a+b=15c.

For two multiples one has A≥2: at A=1 the height divides 1, giving p=3B−1, impossible. Since B≥3, the equation gives x≤6p/19, hence |i|≥p/19 and i<0. As p≥73, already 11p<180i². This finishes the bound in both branches.

Independent full enumeration on all 30 hard primes below 2000 checked the one-third inequality on all 630 triples, and the tangent inequality on 18000 inverse-triple and coprime-slope pairs with v≤12. The two equality examples were checked by primality trial division and the cleared equation. The strip classification and its application to strict triples are written proofs. These restrictions on possible first denominators give no pointwise existence theorem for arbitrary hard primes.
