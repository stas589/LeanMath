# The least quadratic nonresidue does not bound the first normalized index

Let p ≡ 1 (mod 24) be prime and let ℓ be its least positive quadratic nonresidue. For a strict solution 0 < x < y < z of 4/p = 1/x + 1/y + 1/z, put g = gcd(x,y,z), j = x/g. The first successful index can exceed ℓ.

| p | ℓ | First j | One triple at that index |
|---:|---:|---:|---|
| 18490201 | 13 | 14 | (4631032,2523912440,3333403451571460) |
| 191732041 | 11 | 14 | (47947340,160383852300,2196480238922967450) |

Both inputs are prime. The character is +1 on every positive integer below the displayed ℓ and −1 at ℓ. For either input, IndexCounterexamples.lean proves directly for **every** strict solution that x ≥ 14 gcd(x,y,z), and verifies equality in the indicated triple. These are counterexamples to an index bound; both inputs satisfy the strict Erdős–Straus assertion.

## A divisor test starting directly from the equation

Let 0<j<p and p>2 be prime. There is a strict solution with x=gj, y=gu, z=gv for some positive integers g,u,v if and only if there are integers 0<q<p and d | j², d>0, such that 4j | p+q and at least one of the following holds:

* q | pj+d.
* d<j and q | j+d.

Here g need not be the full gcd. At the smallest successful j it must be: replacing g by the full gcd would otherwise produce a smaller positive index.

For necessity write q=4gj−p, so 0<q<p by the strict bound 2x<p. Clearing fractions gives quv=pj(u+v), whence D=qu−pj and E=qv−pj satisfy DE=(pj)² and 0<D<pj<E. If p does not divide D, then D divides j². Otherwise write D=pd; now d<j<p and d divides j². In the latter case q divides p(j+d), and q is coprime to p. This gives the two alternatives.

Conversely, in the first case set D=d and E=p²j²/d. In the second set D=pd and E=pj²/d. Then D<pj and q | pj+D. Since q is coprime to pj (use 4j | p+q, prime p and j,q<p), it is coprime to D. The equation DE=(pj)² gives q | pj+E. Thus u=(pj+D)/q and v=(pj+E)/q are integers, with j<u<v, and g=(p+q)/(4j) gives the required triple. In either case the common scale is exact precisely when gcd(d,j²/d)=1: for every prime r|j the unit q identifies divisibility of u,v by r with divisibility of D,E, and p is also a unit at r. Equivalently d is the square of a divisor c of j with gcd(c,j/c)=1.

The Lean proofs check the two numerical exclusions using complete factorizations of pj+d, enumerating all complementary divisor residues; in the second alternative q≤j+d is already small. This proof connects the exclusions to the original rational equation without a completeness assumption about an enumeration program.

## A positive construction and its exact scope

If p≡1 (mod K) and p is a quadratic nonresidue modulo the prime L in the table, a strict solution exists with normalized index at most H. By reciprocity this concerns L a nonresidue modulo p, whether or not it is the least one.

| L | K | H | Nonsquare residues p mod L paired with their guaranteed indices |
|---:|---:|---:|---|
| 5 | 24 | 2 | 2,3 → 2 |
| 7 | 24 | 2 | 3,5 → 2; 6 → 1 |
| 11 | 1872 | 36 | 2,6 → 36; 7,8 → 3; 10 → 1 |
| 13 | 3960 | 18 | 2,7 → 18; 5,8 → 5; 6,11 → 2 |

Choose coprime a,c and a constant q such that q | pa+c and 4ac | p+q. Put b=(pa+c)/q and g=(p+q)/(4ac). Then (gac,gbc,pgab) works in the table, with a<b and c<pa since the primes exceed the listed shifts. The common divisor is exactly g: the three reduced coordinates have no common prime by coprimality of a,c, the equation bq=pa+c, and p∤ac. In particular at the two difficult residues modulo 11 use (a,c,q)=(9,4,143) or (4,9,143), respectively. These give p≡11233 or 14977 modulo 20592. At the two difficult residues modulo 13 use (2,9,143) or (9,2,143). The complete fixed shifts are checked by LocalIndex.lean. Its sufficient theorem concludes the strict rational equation and x ≤ H·gcd(x,y,z). The guard p>q is automatic since p≡1 modulo the listed K and p>1, and each row's K exceeds its largest shift.

Each displayed index is sharp for covering its entire specified progression by finitely many normalized formulas of the following kinds: direct triples, inverse triples with constant shift q, and inverse triples with constant complement b. The statement allows an arbitrary finite collection and extra congruence subdivisions. It gives no lower bound for arbitrary individual solutions using unbounded q and b.

To see sharpness, fix a nonsquare residue r in the range 1≤r<L. For any finite list of proposed formulas, prescribe p≡1 at every prime power in their tests outside L, and p≡r at every power of L in those tests. Include K and L themselves. These congruences are compatible and reduced, so their intersection contains a positive density of primes relative to all primes. One may require L to be the least nonresidue by including all primes below it in the first prescription and 8 in the modulus.

Here is the finite test for which formulas of a given index survive this choice. For a modulus m let m' be its part prime to L and m₀ its L-part. A requirement m | A p+C survives precisely if m' | A+C and m₀ | A r+C. For j=ac and an inverse row, either prospective constant k (shift or complement) must divide

    S = (a+c)' · (ar+c)₀.

Indeed k | ap+c is necessary. For each divisor k of S, a constant shift passes precisely when 4j | p+k passes the two modular tests. A constant complement k>a passes precisely when 4jk | p(a+k)+c passes. For a direct row use j=ac, a<c and test t | a+c and 4j | p+t. This lists all candidates at each fixed index. The exhaustive integer check in local_index.py returns no surviving formula below the corresponding table entry, and at least one at that entry. Consequently for every T there are primes in each progression at which every solution below its tabulated index has **both** q>T and b>T and is inverse. One can even require that index 1 succeeds on those primes by imposing p≡−1 modulo a new prime q≡3 modulo 4 above T; its divisibility into p+1 supplies the extra solution for p>q. Thus sharpness of the finite constructions is distinct from an individual minimum index.

## Search and reproducibility

For all 82887 hard primes up to ten million the first index was strictly less than ℓ. The largest ratio in that interval was 11/13 at p=5101441. The segmented search in index_search.py first removes progressions with an explicit solution at j≤10 using a fixed shift less than 1000. This removal only applies above 1000 and after the proof that ℓ=5,7 already have j≤2. For all remaining potential counterexamples it uses exact factorization of the linear forms and the direct and inverse tests at every smaller index. The two displayed cases can also be verified directly from their Lean certificates without running the search.


Extending the search to ten billion gave exactly eight primes with first successful index j≥ℓ. For (ℓ,j)=(11,11),(11,12),(11,14),(13,14),(13,15),(13,17),(17,19) the counts were 1,1,1,2,1,1,1 respectively. The largest j/ℓ was 17/13, first at p=1533847681. The program ran exact divisor searches after sieving on 36900 primes in [1001,10¹⁰]; smaller inputs were already included in the independent ten-million census. At each of the eight exceptional inputs a separate enumeration using both alternatives of RawIndex.scale_iff, without the coprime split search, verified the first index. The finite counts are computational, while the two counterexamples above have individual kernel-checked proofs.
