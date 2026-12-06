# All nonsquare denominator ratios occur together at suitable odd powers

Let L≥5 be prime and M=L^s with s≥1. For a strict solution at N=L^k, type I has one denominator divisible by N and the other two coprime to N. Type II has two denominators divisible by N and the other one coprime to N. In type I take the negative ratio of the two unit denominators, in either order. In type II first reduce the ratio of the two multiples to coprime terms, then take its negative, in either order.

**Simultaneous realization.** There is an odd k≥s for which the ratios of strict solutions at N realize every nonsquare unit modulo M, separately in each type. The same holds for all sufficiently large odd multiples of k. One can choose k≤exp(C log² M) with an absolute C. For a fixed L one can also arrange arbitrarily many distinct triples of each type per residue. A cube does not always suffice: at 37³ type II misses 5 and 15 modulo 37, and at 37⁵ it realizes all 18 nonsquares.

**Polynomial progressions.** At a single distinguished prime L, the exact test for a locally applicable polynomial identity uses the type I ratios at L^(2j−1) to precision 2j−1 and the type II ratios at the same power to precision j. The union of these congruence classes is open and dense in the L-adic nonsquares. Its conditional Haar probability is nevertheless Oε(L^(−2/5+ε)) as L tends to infinity. Here “locally applicable” fixes p=1 at all other prime powers used by a formula, as defined in prime-power-transposition.md. Density means every prescribed nonsquare residue contains a smaller class giving a strict solution under these auxiliary comparisons. It does not show that the entire prescribed class is covered.

## The necessary sign

The following argument also works with Jacobi symbols at an arbitrary odd input N>1. Use the elementary fact (v/f)=1 for positive v and f≡−1 modulo 4v. For the odd part v₀ one has (v₀/f)=(−f/v₀)=1 by reciprocity. If 2 divides v, the supplementary law at 2 applies since f≡7 modulo 8.

For type I the reduced coordinates from prime-power-transposition.md give 4mabk'=N(a+b)+k', with gcd(a,b)=1 and a,b,k' coprime to N. Write F=(a+b)/k', f=NF=4mab−1. We have (ab/f)=1 and (ab/F)=(−1/F) since b≡−a modulo F. Multiplicativity gives (−ab/N)=(−1/N)(−1/F)=(−1/f)=−1. This is the symbol of either negative ratio.

For type II write 4DABC=NA+B+C, where B,C are coprime and both are units at N. These coordinates follow by writing the two multiples as NtB,NtC in reduced ratio, as in the preceding note. With f=4DAB−1 one has fC=NA+B. Thus (N/f)=(−AB/f)=−1. Reciprocity gives (−f/N)=(N/f), and f≡B/C modulo N. For N=L^k a negative symbol is possible only for odd k, and the ratio is a nonsquare modulo L. If k≥s this is equivalent to being a nonsquare unit modulo M.

## A common construction for both types

Take H≡3 modulo 4 with H | N+1 and let C=(N+1)/H. Assume N is sufficiently large relative to H and that H and H+1 are units at L. The following triples all have strictly increasing positive denominators:

* Type II at either odd residue of N modulo 4: put D=(H+1)/4 and use (DC,ND,NDC).
* Type I when N≡1 modulo 4: put m=(N+H)/4 and use (m,mC,NmC).
* Type I when N≡3 modulo 4: put m=(N+1)/(4H) and use (m(H+1),mH(H+1),NmH).

Since C≡1/H modulo M when M | N, one orientation in every row gives the ratio −H modulo M. The coordinates explicitly show the claimed divisibility types. Each row gives the identity by clearing fractions. For distinct H the type II middle denominator changes. The first denominator of type I increases with H in the second row, and decreases with H in the third row.

Here is a construction with one auxiliary prime that also gives multiplicity. Choose a generator g modulo L². By Dirichlet's theorem and CRT there is a prime h≡3 modulo 4 with −h≡g modulo L². Then −h generates the units at every L^s. Quadratic reciprocity gives (L/h)=(−h/L)=−1. Consequently w=(h−1)/2 is odd and L^w≡−1 modulo h. For k=w h^d, the lifting-the-exponent lemma gives v_h(L^k+1)=v_h(L^w+1)+d≥d+1. Hence we can use H=h^i for every positive odd i≤d+1. Each such H has H+1 a unit at L, and −H=(−h)^i runs over the nonsquares as i runs over the odd classes modulo φ(M). For large d all H≤h^(d+1) are smaller than N−1. With k≥s each nonsquare has at least floor((d+1)/φ(M)) different triples in each type. Odd multiples of k preserve the divisibilities H | N+1 and the residue of N modulo 4. For L=17 one may take h=3, since −3 generates modulo 17 and (−3)^16≡171 modulo 289.

## Bounding a common exponent

For the uniform bound take any generator g modulo M and let J=floor(log₂(φ(M)−2)). Choose h₀≡3 modulo 4 with −h₀≡g modulo M. For 1≤j≤J choose primes h_j≡3 modulo 4 with −h_j≡g^(2^j−1) modulo M, taking h₁=h₀. All other classes are distinct. Linnik's least-prime theorem for the modulus 4M gives h_j≤C₁ M^C₂ with absolute constants. See D. R. Heath-Brown, *Zero-Free Regions for Dirichlet L-Functions, and the Least Prime in an Arithmetic Progression*, Proc. London Math. Soc. 64 (1992), 265–338, DOI 10.1112/plms/s3-64.2.265.

Each (L/h_j)=−1. Start with the odd exponent k₀=h₀^(J+1) lcm_j((h_j−1)/2), including j=0. Every h_j divides L^k₀+1 and h₀^(J+2) divides it by the same lifting argument. For every choice of binary digits ε_j use the divisor

    H = h₀ ∏_{ε_j=1} (h₀ h_j).

It is 3 modulo 4, and −H represents g^(1+Σ ε_j 2^j). Choosing just the digits of each desired odd exponent minus one realizes every nonsquare. For those choices H+1 is a unit at L since the exponent is odd. The sizes of k₀ and all H are bounded by exp(C₃ log² M), as only O(log M) polynomial-sized factors enter. Multiply k₀ by a sufficiently large odd number of size O(1+s+max log H) if needed. This makes k≥s and L^k>2 max H+2 without changing the order of the stated bound. Applying the three formulas completes the proof.

## Recovering polynomial identities and their precision

Write N=L^(2j−1), S=L^(j−1) and T=SL. For a type II ratio not 1 modulo L take the equation

    4D A m n=N A+m+n.

Here A,D,m,n are units at L: m,n are the reduced coordinates, and m+n being a unit modulo L forces A to be a unit since A | m+n. D divides the unit denominator. Set f=4ADm−1, h=4ADn−1. Direct multiplication yields

    fn=NA+m,       fh=4A²DN+1.

Thus f≡m/n modulo T. Put a=SA, d=LD. Then 4a²d+1=fh and 4ad=4ADT. For p≡1 modulo 4AD and p≡−m/n modulo T, set c=(p+f)/(4ad) and b=ch−a. One has fb=pa+c. Therefore (dca,dcb,pdab) is a strict triple for p>f. This gives a polynomial formula at the reduced precision j for every such type II ratio. For a type I ratio use the fixed-shift construction of the preceding note at full precision: if 4mabk'=N(a+b)+k', then the shift N(a+b)/k' works after imposing p≡−b/a modulo N and p≡1 modulo the auxiliary factors. They are prime to L for a ratio not 1 modulo L.

Conversely the seven-family reduction in prime-power-transposition.md shows that every successful test at an L-adic nonsquare outside ±1 modulo L is obtained in this way. In the case with an increased exponent k=e+i, 0≤i≤e, only odd k occur. The available precision e is at least (k+1)/2, which suffices for the converse construction just proved. The other type II cases use full precision and are included automatically. Thus the union is exact on this domain. If −1 itself is a nonsquare residue modulo L, then L≡3 modulo 4; the whole class u≡−1 modulo L is already covered by the fixed shift L at split a=c=1, with p≡1 modulo 4. The solution at L corresponding to this equal-coordinate ratio can have repeated denominators before transposition. In this exact union the typed solutions used as input may have repeated denominators; the resulting identities at sufficiently large p are strict. The simultaneous realization above supplies strict input solutions as well, at the exponents established there.

The union is open because each ratio test fixes finitely many digits. For density, fix any nonsquare class modulo L^s. Use simultaneous realization with k large enough that j=(k+1)/2≥s. The type II construction fixes j digits, agrees with the prescribed s digits, and requires only p≡1 at auxiliary prime powers away from L. This proves density. The earlier uniform bound on the measure of the union gives the probability assertion; adding an exceptional class ±1 costs O(1/L). Equivalently, a whole nonsquare residue class at any specified precision has a finite polynomial cover on p≡1 modulo some auxiliary K coprime to L exactly when its L-adic cylinder is contained in the union. For the forward implication freeze a failed profile against the finite list and apply Dirichlet as in the earlier proof. For the reverse use compactness of the cylinder to take a finite subcover, then combine the finitely many away moduli.

## Checks at 17 and 37

The compressed_roots.py enumeration uses B≤C and DBC≤N/2, from A(4DBC−N)=B+C. If D≤C, enumerate D,B subject to DB²,D²B≤N/2, then factor (4DBA−1)(4DBC−N)=N+4DB². If C<D, enumerate B,C with BC²≤N/2 and test A | B+C. This lists the normalized type II ratios relevant outside the class 1. The proof of DBC≤N/2 uses B+C≤2BC≤2DABC. All integer progressions reported by the script have their congruences and strict identities checked.

In the two fibres 5 and 7 modulo 17, type II at 17³ contributes eight two-digit residues. At three digits, type I at 17³ adds 16 residues outside those eight cylinders; type II at 17⁵ adds a further 30. At four digits type II at 17⁷ adds 68. Consequently the tests reading at most four digits of the distinguished prime cover 3162 out of the 9826 four-digit lifts in those two fibres, with an appropriate fixed auxiliary congruence. This last finite count concerns the ratio tests truncated at four digits; deeper tests may add classes. Two of the two-digit constructions are p≡8065 or 11089 modulo 48552; both are verified for every nonnegative progression parameter in Lean.

At 37³ independent enumerations of the original triples and the type II parameters agree on the missing ratios 5 and 15 modulo 37. Type I realizes every nonsquare there. At 37⁵ type II realizes every nonsquare; for the two formerly missing ratios one can take D=35,A=165105 and the unordered pair {m,n}={1,495314}. CompressedLift.lean verifies the construction identities, strict ordering, reciprocity seed, and exponent lifting. RatioSign.lean verifies both Jacobi-sign deductions for the normalized coordinates. The group-theoretic, counting, compactness and common-exponent arguments are written proofs. No descent from these prime powers to a solution at every prime input is known here.
