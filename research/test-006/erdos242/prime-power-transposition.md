# Which nonsquare classes can a finite family of polynomial identities cover?

Let L≥5 be prime. A polynomial identity here means three rational-coefficient polynomial denominators giving 4/n, positive and integral on all sufficiently large integers in a specified primitive arithmetic progression. The identities may use additional congruences, different polynomials on different progressions, and arbitrary fixed moduli. Repeated denominators are allowed in the obstruction below. The constructive examples have strictly ordered denominators.

**Result.** Apart from at most Oε(L^(3/5+ε)) residues r modulo L, every quadratic nonresidue r has the following property. For every fixed K coprime to L and every finite list of polynomial identities, a reduced progression of primes p≡r (mod L), p≡1 (mod K), escapes the whole list. One may require L to be the least positive quadratic nonresidue modulo p, and at the same time require a strict solution at normalized index one on every sufficiently large prime in the escaping progression. Constants are uniform in L. In particular for every sufficiently large L, knowing the least nonresidue alone cannot give a finite polynomial cover. This concerns finite polynomial methods; the full strict Erdős–Straus conjecture remains open.

The proof below uses the seven-family classification and the uniform counting bounds of C. Elsholtz and T. Tao, *Counting the number of solutions to the Erdős–Straus equation on unit fractions*, Propositions 1.6, 1.7 and 1.9, arXiv:1107.1010. The contribution here is a reduction of the seven families at one distinguished prime to denominator ratios of solutions at its powers, and the resulting estimate after arbitrary finite congruence subdivisions. No priority claim is intended.

## Testing a congruence family

Choose a unit u in the L-adic integers. At each prime power away from L test p=1; at each power of L test p=u. These instructions for any finite list of moduli are ordinary compatible congruences. Call u captured if it passes one of the classified families, with some fixed positive integer parameters. We can discard u≡±1 modulo L in estimating the number of exceptional residues. In the rest of the proof u is outside these two classes.

Write T=L^e for the full power of L at which a congruence reads u. A modulus with no L factor cannot give a capture if all tests ignore L: it would make a primitive square class (the class of 1) polynomially solvable, excluded by the square obstruction recalled before Proposition 1.9. Use the following two identities with positive parameters:

    I.   4mabk = T(a+b)+k,      denominators (mak, mbk, Tmab).
    II.  4mABC = TA+B+C,        denominators (mBC, TmAB, TmAC).

They give decompositions of 4/T by direct multiplication. A type I solution has one denominator divisible by T and two coprime to T; a type II solution has two divisible by T and one coprime to T. In the constructions below all displayed parameters in I and II are units at L. Thus each ratio used can be recovered from the ordered denominators by modular division, cancelling the common T in the type II pair. Reordering the triple changes the number of possible ratios by at most an absolute factor.

Here are all seven cases. Congruences and divisions involving u are taken modulo T unless otherwise specified.

1. **Fixed shift.** Suppose p≡−f modulo 4ac and ap≡−c modulo f, with gcd(f,4ac)=1. Reduce a,c to coprime terms if needed, weakening the first modulus. If L divides f, write f=TF. Then F divides a+c and 4ac divides TF+1. Put k=(a+c)/F and m=(TF+1)/(4ac). Identity I holds with coordinates a,c in place of a,b, and u≡−c/a. Since u≠1 modulo L, a+c is a unit at L, and hence so is k. If L divides ac instead, f divides a+c, and this is the direct-divisor case below. If reduction removes the entire L factor, the square-class exclusion applies.

2. **Direct divisor and its inverse.** These are the two families h | a+b with p≡−h or p≡−1/h modulo 4ab, with h a unit there. We may cancel gcd(a,b), since it is coprime to h. L divides one of a,b; write the two coordinates as TA and B. Set C=(TA+B)/h. Since h+1 is divisible by 4AB, take m=(h+1)/(4AB). This gives II. The root is either −B/C or −C/B, since hC≡B. The parameters are units because h and B are units and h≠−1 modulo L.

3. **Fixed divisor of 4a²d+1.** Suppose f | 4a²d+1 and p≡−f modulo 4ad. Put T equal to the L-part of ad, S to that of a, A=a/S and D the part of d prime to L. Then 4a²d=4A²DTS. For h=(4a²d+1)/f both f and h are −1 modulo 4AD, since fh≡1 there. Write f+1=4ADm and h+1=4ADn. Multiplying gives

       4DAmn = (TS)A+m+n.

   This is II at TS, with common factor D and coordinates A,m,n. Since f≡−u modulo T, both m and n are units at L. Modulo T one has (h+1)/(f+1)≡1/f, so u≡−m/n. Here the power at which we get a solution can exceed T: it is L^(e+i) with 0≤i≤e. The root is read only modulo T.

4. **Linear root with fixed divisor modulus.** Suppose p≡−4c²d modulo f, with 4cd | f+1. Necessarily L divides f. Write f=TF. Then F | 4c²d+1; put G=(4c²d+1)/F. Writing TF+1=4cdm gives G≡−T modulo 4cd. Set G+T=4cdn. Multiplication gives

       4dcmn = T(m+c)+n.

   This is I with coordinates m,c,n and common factor d. We have u≡−4c²d≡−c/m. All parameters are units at L: for n use 4c²d+1≡1−u. This case and the preceding one account for two separate families in Proposition 1.9.

5. **Quadratic root.** Suppose p≡−f modulo 4cd and p²≡−4c²d modulo f, with gcd(f,4cd)=1. If L divides cd, the second test at p=1 gives f | 4c²d+1, reducing to case 3. If L divides f, the first test at the other primes forces f≡−1 modulo 4cd. This is impossible. Indeed f>1 and f≡3 modulo 4. For the odd part d₀ of d, quadratic reciprocity gives (d₀/f)=(−f/d₀)=1 in Jacobi symbols. If d is even, f≡7 modulo 8 also gives (2/f)=1. Thus (−4c²d/f)=−1, whereas a unit square modulo f has symbol +1. The proof uses the unit condition gcd(f,4cd)=1.

6. **Combined linear congruence.** The last family has p≡−4a²d−h modulo 4adh with gcd(4ad,h)=1. Split it into p≡−h modulo 4ad and p≡−4a²d modulo h. When L divides ad use case 3 with f=h; when L divides h use case 4. Cases 1, 3, 4, 5 and 6 each treat one family, and case 2 treats two.

## Counting the roots

For each e let N_e count possible residues u modulo L^e obtained at that depth, excluding ±1 modulo L. The ratio recovery and the possible exponent increase in case 3 give

    N_e ≪ f_I(L^e) + Σ_{i=0}^e f_II(L^(e+i)).

Here f_I and f_II are exactly the typed solution counts in Elsholtz–Tao, up to permuting denominators. Their bounds are f_I(n)≪δ n^(3/5+δ), f_II(n)≪δ n^(2/5+δ). Both counts vanish for every odd square. At e=1 this gives N₁≪ε L^(3/5+ε), since the i=1 term vanishes. For e≥2 the type I terms can start at e=3, and every nonvanishing type II term has e+i≤2e−1. Summing normalized sizes as geometric series gives

    Σ_{e≥2} N_e / φ(L^e) ≪ε L^(−4/5+ε).

Indeed the type I tail starts at exponent −6/5+3δ, and the type II tail is bounded by the sum of Oδ((e+1)L^(−e+(2e−1)(2/5+δ))), starting at −4/5+3δ. Choose δ sufficiently small in terms of ε. The left side bounds the Haar probability in the L-adic units covered at depth at least two, with no disjointness assumption.

A full residue fibre modulo L has probability 1/(L−1). Outside the N₁ residues, at most Oε(L^(1/5+ε)) further fibres can be captured in full, even by taking the union over **all** parameter choices. In every remaining fibre choose one uncaptured u. For any proposed finite list of polynomially soluble progressions use Proposition 1.9 to cover their sufficiently large primes by finitely many of the seven classified tests. Freeze the finitely many digits of u involved, together with the value 1 at the required other prime powers. Each test still fails on the resulting reduced progression. Include 24K and every prime below L on the away side (with L excluded); quadratic reciprocity then makes every smaller prime a quadratic residue of p while L is a nonresidue. Dirichlet's theorem gives infinitely many such primes. Optionally add p≡−1 modulo a new prime s≡3 modulo 4. For p>s, the shift s and split a=c=1 give the strict triple (g,gb,pgb), g=(p+s)/4 and b=(p+1)/s>1. This proves the stated distinction between escaping a given list and failure of the original equation.

## What the first digit detects exactly

Consider a nonsquare r≠±1 modulo L. At depth one the captured residues are **exactly** the negatives of the two ratios of the prime-to-L denominators in a type I solution at L, or of the two L-multiple denominators in a type II solution after reducing their ratio. The preceding classification proves containment, since the stretched exponent two vanishes. Conversely each such ratio gives a single strict polynomial construction after one auxiliary restriction p≡1 modulo K coprime to L.

For type I write the two prime-to-L denominators as d a,d b with gcd(a,b)=1, and the third as Lz. Clearing the equation and reducing modulo a and b yields ab | z. Write z=mab. The resulting equation 4dmab=Lm(a+b)+d gives d=mk and identity I. Since k is prime to L it divides a+b. Put F=(a+b)/k and f=LF. Then 4abm=f+1 and F is a unit at L since r≠1. Require p≡1 modulo lcm(24,4ab,F) and p≡−b/a modulo L. The fixed shift f divides pa+b and 4ab divides p+f. It constructs a strict triple for p>f; interchanging a,b realizes the other ratio.

For type II write the two multiples as LdB,LdC with gcd(B,C)=1 and the other denominator x. The equation x(B+C)=dBC(4x−L) forces BC | x. Set x=mBC. Now m(B+C)=d(4mBC−L); since m is a unit at L we have d=mA and identity II. Moreover B,C are units and so is A when r≠1. Set h=4mAB−1, so that hC=LA+B. In a direct row take the two distinct factors LA,B with shift h; they are distinct since B is a unit. The conditions p≡−h modulo 4LAB are compatible with p≡1 modulo 4AB and p≡−B/C modulo L. For sufficiently large p the two fixed factors LA,B may be ordered increasingly to give strictly ordered denominators by the direct construction. Swapping B,C gives the other ratio. One may impose 24 on the away side in each construction.

Consequently among nonsquare residues admitting a finite polynomial cover for some auxiliary K, all but Oε(L^(1/5+ε)) already come from a typed solution at the prime L itself. This follows by the higher-depth fibre bound, allowing the two discarded residues. It makes the main set explicitly computable from one finite Egyptian-fraction problem for each L.

## Constructive examples at 17³

For the fixed-shift construction take coprime a,c with a≤c and L∤ac. Put T=L^e and seek q=TF with F | a+c and 4ac | q+1. Write k=(a+c)/F and n=k(q+1)/(4ac). Then

    (4na−T)c = Ta+k,      k | n.

Consequently T/(4a)<n≤2Ta/(4a²−1) and a≤(T+1)/2. Conversely loop through these finite ranges and k | n; retain integral c≥a with k | a+c and the stated coprimalities. The equation gives exactly the requested divisibility. Restore both orientations and take u≡−c/a modulo T. For a nonsquare u, F is prime to L. With K=lcm(24,4ac,F) the conditions p≡1 modulo K and p≡u modulo T give the strict inverse triple for p>q. Here K can depend on the row.

At L=17 the prime-level ratios miss exactly the nonsquares 5 and 7. At T=4913 the enumeration gives 12 distinct lifts of 5 modulo 17 and 12 distinct lifts of 7 modulo 17. A second enumeration starting with the smallest denominator x and factoring (Tx)² recovered precisely the same 24 residues from type I solutions. These counts concern the stated construction. The script prints the parameters, the CRT residue and the full modulus for each row and checks its denominator identity. For two lifts we have particularly small normalized index 78. They give p≡5816929 or 90433513 modulo 121095624. Take (a,c)=(78,1) or (1,78), respectively, with q=388127. Then g=(p+q)/312, b=(pa+c)/q and the triple is (gac,gbc,pgab). PowerTranspose.lean checks both progressions for every nonnegative progression parameter, together with the algebraic identities used above. The counting theorem and the seven-case analysis are written proofs.

For comparison there is also a finite test for the type II coordinate equation in case 2 at an exact positive integer L-adic input r. Interchanging B,C as needed, it has A(4mBC−T)=B+C and Tu=rB+C for some u≥1. Hence C,u≤(r+1)/2 and m≤(r+3)/4: use 2BC≤T≤rB+C and 4mBC≤(r+1)B+2C. Set E=4mCu−r. Then (EA−u)B=(A+u)C forces E>0 and (EA−u)(EB−C)=uC(E+1). Enumerating divisors recovers all candidates without an upper limit on T. For r=5 the possible positive T are 2,3,6,7,8,12. For r=7 they are 2,5,10,11,15,18,22,23,30,44. Neither list contains a power of 17. This last finite test concerns only that coordinate equation.
