# A subpolynomial exponent for realizing all nonsquare ratios to high prime-power precision

Fix an odd prime L≥5. For each precision s≥1 there is an odd integer k≥s satisfying

    log k ≪_L (s log(2s))^(2/5)

such that, at the single input N=L^k, every nonsquare unit modulo L^s occurs as a negative denominator ratio in each of the two strict Erdős–Straus types. In type I take the two denominators coprime to L; in type II cancel the common N from the two multiples. Either orientation is allowed. In particular k=(L^s)^o(1) as s→∞ for fixed L. If L≡1 modulo 24, the realizing integral ratios can all be chosen to occur for the first time at this same exponent (after replacing k by 3k).

The prior bound in odd-power-ratios.md gives log k≪log²(L^s). The construction here changes how precision is lifted above L. It applies to powers and gives no descent of a solution to L itself.

## An odd exponent with closely spaced divisors

Take a parameter Y≥3. Let K₀ be the square of the lcm of all odd integers ≤4Y, multiplied by the least power of 3 at least s. Then K₀ is odd and log K₀≪Y+log(2s) by the elementary Chebyshev bound. In the increasing list of its divisors below s starting with 1, append s as an endpoint. Consecutive entries have gap

    G ≪ 1+√Y+s/Y^(3/2).

To see this, for an integer x≤s choose the least power T of 3 with u=x/T≤Y² (take T=1 if possible). For u sufficiently large let a be the least odd integer ≥√u and b the least nonnegative even integer ≥√(a²−u). Then a²−u=O(√u), b=O(u^(1/4)), and v=(a−b)(a+b) is a product of positive odd integers ≤4Y. It is at most u and u−v=O(1+u^(1/4)) by rounding upwards. Bounded u≥1 uses v=1. The integer Tv divides K₀, is ≤x and falls short by at most O(1+√Y+s/Y^(3/2)), since T≤max(1,3s/Y²). Apply this at one less than the next list entry. The case s=1 is covered by the base construction below.

## Copies of cyclotomic factors with prescribed residues

From the construction at precision one in odd-power-ratios.md, fix an odd k_b depending only on L. For every nonsquare class modulo L there is H₀|L^k_b+1 with H₀≡3 modulo 4 and −H₀ in that class. Explicitly one may choose a prime q≡3 modulo 4 with −q primitive modulo L, by Dirichlet and CRT. Reciprocity gives (L/q)=−1, so L^((q−1)/2)≡−1 modulo q. Multiplying that odd exponent by a sufficiently large power of q puts q^i|L^k_b+1 for every odd i≤L, by lifting the exponent. Those q^i supply the H₀.

Choose R distinct primes greater than s, prime to K₀k_b and odd. For large s in the parameter choice below they may all be taken in (s,2s]: K₀ has no prime factor exceeding s then, k_b is fixed, and R=o(s/log s). Let k be lcm(K₀,k_b) times their product. It is odd. For every odd divisor d of K₀ below s and every nonempty even subset of these primes with product r, set

    V(d,r)=Φ_{2dr}(L).

These positive integers all occur as distinct *polynomial factors* of X^k+1 before evaluation. Their product, together with X^k_b+1, divides X^k+1 in Z[X]: the latter base polynomial uses only indices 2e for e|k_b, and the index 2dr uniquely identifies d and r. This supplies divisibility after evaluation even if two integer values have a common prime.

Each V(d,r) is 1 modulo 4. At L≡1 use Φ_n(1)=1 for n>1 not a prime power. At L≡−1 use Φ_{2dr}(−1)=Φ_{dr}(1)=1 because dr contains at least two distinct odd primes. Also

    V(d,r) ≡ Φ_{2d}(L) modulo L^s.

Indeed attaching any new prime t|r to the index n gives Φ_{nt}(L)Φ_n(L)=Φ_n(L^t)≡Φ_n(0)=1 modulo L^s. Each step inverts the residue; an even number of steps restores it. Thus each d has 2^(R−1)−1 independently available copies of its original residue, all factors 1 modulo 4. Copies for different d have disjoint polynomial indices.

## Lifting all digits and keeping the exponent small

Let j run through the divisor positions in the list, excluding the terminal s. For an odd prime L, 1+L^j generates the group of units congruent to 1 modulo L^j, reduced modulo L^(j+g), where g is the gap to the next position. In fact its order is L^g by v_L((1+L^j)^t−1)=j+v_L(t), and that subgroup has exactly L^g elements. Therefore every unit congruent to 1 modulo L is a product, modulo L^s, of (1+L^j)^e_j with 0≤e_j<L^G. Choose the digits in increasing order and correct the residual quotient up to the next position at each step.

For odd j, 1+L^j=∏_{d|j} Φ_{2d}(L). The required multiplicity of each d in the full product is less than s L^G. Take R=O_L(G+log(2s)) large enough to have at least that many even nonempty subsets. Select distinct copies for each d. Given a prescribed nonsquare u, start from H₀ for its reduction modulo L and realize the principal unit u/(−H₀) by this selection. Multiplying H₀ by all selected integer factors gives H|L^k+1 with H≡3 modulo 4 and −H≡u modulo L^s.

Choose Y comparable to (s log(2s))^(2/5). Then log k≪_L Y+log(2s)+(1+√Y+s/Y^(3/2)+log(2s))log(2s)≪_L (s log(2s))^(2/5). The claimed prime supply follows from the prime number theorem. Bounded s is absorbed in the implied constant. Since K₀≥s, the desired precision is available at the input.

For completeness put C=(N+1)/H. Type II uses (DC,ND,NDC) with D=(H+1)/4. At N≡1 modulo 4 type I uses (m,mC,NmC) with m=(N+H)/4. At N≡3 use (m(H+1),mH(H+1),NmH) with m=(N+1)/(4H). Clearing fractions verifies each triple, and −C⁻¹≡−H modulo L^s in the first two rows, while the type I pair in the last row has ratio H. The integers H≥3, C≥2 and H+1<N for large N ensure strictness; both H and H+1 are units at L since u is a nonsquare. For hard L replace k by 3k keeping the same divisors H. Now b=(L^(3k)+1)/H exceeds 2L^floor(3k/2)+1 for large k, since H≤L^k+1. Also L does not divide b+1. The first-occurrence criterion in first-power-ratio.md applies to each 1:b; enlarging bounded initial k by an odd multiple handles the finitely many small cases.

## Typical exponents on the same base progression

There is a stronger multiplicity result if the exponent may range over almost all odd multiples of the fixed k_b. Fix 0<α<log(2)/log L and ε₁>0, and let s(k)=floor(α log log k). In relative natural density one on those multiples, *each* nonsquare modulo L^s(k) has at least

    exp((log k)^(log 2−ε₁))

distinct strict solutions of each type at L^k. For hard L the exact integer ratios used for all of them first occur at exponent k.

Indeed on a dyadic interval of exponents [K,2K] all but a relative o(1) of the odd multiples have at least (1−o(1))log log K distinct prime factors larger than 2+α log log(2K) and prime to k_b. One can count only primes up to K^(1/4) here: on the multiples of 2k_b shifted by k_b each divisibility has mean 1/q+O_{k_b}(1/K), and for two distinct q,q' the mean is 1/(qq')+O_{k_b}(1/K). Mertens and the resulting variance O(log log K) prove concentration. Removing the primes up to 2+α log log(2K) costs o(log log K) in the mean.

Reserve one such prime Q, and let the other distinct primes be the tags. Use only d=1. There are P≥(log k)^(log 2−o(1)) nonempty even subsets. Each gives a different polynomial index 2r and a positive factor Φ_{2r}(L) congruent to 1+L modulo L^s(k) and 1 modulo 4. Every product of them times the appropriate fixed H₀ divides L^(k/Q)+1; the index sets are disjoint from the base polynomial factors. Distinct subsets of the P integer factors have distinct products. After cancelling common factors take the largest differing index n. By Zsigmondy's primitive divisor theorem (Zur Theorie der Potenzreste, 1892), Φ_n(L) has a prime divisor of order n for L; here n>6 and L≥5. This prime divides none of the factors with smaller index.

The group of principal units has order D=L^(s(k)−1) and generator 1+L. To lift a given residue choose a subset size in the required class modulo D closest to P/2. Since D=o(P), this size lies between P/3 and 2P/3. There are at least exp(cP) such subsets, proving the displayed lower bound. The resulting different H give different C=(L^k+1)/H and hence distinct integral ratios in the first two construction rows; in the third row the ratio is H itself. In type II the middle denominator also distinguishes H, and in type I the first denominator is strictly monotone in H on the appropriate row. The reserved prime ensures H≤L^(k/Q)+1, which suffices for the first-occurrence criterion for hard L at exponent k itself.

There is a version that does not select a single k_b in advance. Let E be the set of odd k for which every nonsquare modulo L is already represented by −H with H≡3 modulo 4 dividing L^k+1. The conclusion of the preceding paragraph fails on a subset of E of logarithmic density zero. In fact for each fixed b in E the proof works on almost every odd multiple of b using its own base divisors. Apply Davenport and Erdős, On sequences of positive integers (Acta Arithmetica, 1936), to the set of all multiples of E. Its logarithmic density is approximated from below by the densities of the multiples of finite subsets. Subtracting the even multiples gives the same approximation on odd integers: since all generators are odd, the even part is twice the entire set of multiples and has half its logarithmic density. The finitely many base progressions have zero-density exceptions by the proof above; taking the approximation error to zero gives the claim.

CyclotomicPrecision.lean verifies the single-prime inversion identity over arbitrary commutative rings, double inversion, and the near-square gap calculation. The grid and exponent bounds, cyclic-group argument, and factor selection are written proofs. The independent script cyclotomic_precision.py checks 27 exact cyclotomic evaluations and all 1,257 principal units at the three small test precisions. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
