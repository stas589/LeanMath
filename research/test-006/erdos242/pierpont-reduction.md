# A three-class reduction for the strict Erdős–Straus problem on Pierpont primes

Write N=1+2^a 3^b>2 with nonnegative exponents. A strict solution means positive integers x<y<z with 4/N=1/x+1/y+1/z.

**Theorem.** Every prime N of this form has a strict solution, with the following three possible exceptions in exponent space:

| a modulo 5040 | b modulo 5040 |
|---:|---:|
| 1008 | 433 |
| 3528 | 433 |
| 4788 | 433 |

This is a necessary condition on a counterexample. Each row also contains inputs covered by the strip theorem. The prior strip theorem further requires min(a,b,abs(a−b))>1024. In particular any prime counterexample in the family is at least 1+2^3528 3^5473, a 3674-digit integer. The three cells have combined density 1/8,467,200 in the lattice of exponent pairs. This fraction counts exponent classes; it does not estimate the proportion of prime values.

**Composite inputs and equivalence.** A least counterexample among *all* N=1+2^a 3^b must also lie in the same three cells. Consequently it would suffice to solve the three families

    1+2^r 3^433 (2^u 3^v)^5040,    r in {1008,3528,4788},   u,v≥0.

In particular every N in the original family with a odd or b even already has a strict solution, regardless of primality. For composite N the three-cell condition applies to a least counterexample or to the result of odd-power descent.

## Proof

Use the previously verified three-strip theorem when an exponent is at most 1024. In the remaining argument a,b≥1025. A row is a pair of residues modulo P, with the two exponents varying independently. A finite verifier starts at P=120, allowing different rows to refine to periods 720, 2160, 5040 or 15120. To split by k, it visits all k² residue pairs above the original pair. It accepts a terminal row only on one of the following grounds.

1. **Odd-power descent.** If the residues and P have a common odd divisor r>1, write N=1+t^r with t=2^(a/r)3^(b/r). Then t+1 is a proper divisor greater than 2 in the same family. Scaling a strict solution for t+1 solves N. This row contains no primes. Taking a least counterexample justifies the use of descent without assuming anything about the complementary factor.
2. **Scaling.** A fixed q≥5 divides N throughout the row. The verifier checks a strict triple for q by integer cross multiplication and strict comparison.
3. **Fixed first or last denominator.** Write m=(N+s)/4 at the first endpoint or m=(sN+1)/4 at the last. The certificate consists of s,d,f with f dividing m and d dividing f². The inverse, direct and last tests and the reconstruction formulas appear in pierpont-strips.md. One further test at the first endpoint uses its complementary divisor. If s divides N²+4d, gcd(s,4d)=1 and e=m²/d, then 4d(1+4e)≡N²+4d≡0 mod s. Thus s divides 1+4e, which supplies the inverse construction. In every modular row 3≤s≤2500<N.
4. **Quartic factors.** Write N=1+c u⁴ with c=2^(a mod 4)3^(b mod 4). Here u is even. For s=4c−1 coprime to 6 put A=(u²+2u+2)/2, B=(u²−2u+2)/2. Both are positive and m=(N+s)/4=cAB. Every d=d₀ A^i B^j with d₀ dividing c² and 0≤i,j≤2 divides m². At every reachable residue of u mod s the verifier requires some d with either 1+4d≡0 mod s, or m+d≡0 mod s and gcd(s,d)=1. These give strict triples by the first-endpoint formulas. The reachable set is closed explicitly under multiplication by 2^(P/4) and 3^(P/4) modulo s. The two counters can therefore increase independently without leaving this set.

For a fixed factor row the verifier starts at the least A,B≥1025 in the prescribed residue pair. It checks the input residue at (A,B), (A+P,B) and (A,B+P) modulo 4f, or 4 lcm(f,s) if the test uses the separate residue mod s. Equality at these three points implies equality throughout the row: multiplication by either 2^P or 3^P fixes N−1 modulo that modulus. This argument also works at prime powers dividing 6. The same check at modulus q certifies scaling.

The complete tree has 19 internal splits. Successful leaves comprise 2120 descent, 5502 scale, 2520 quartic, 2453 inverse, 716 direct, 106 complementary and 1641 last rows. The only other leaves are precisely the three cells displayed above. Thus a prime or a least counterexample has to lie in those cells. To prove the unconditional assertion for a odd or b even, take a least failure subject to this parity condition. Division of both exponents by an odd number preserves their parities, and all three residual cells have a even and b odd. This contradiction proves the assertion. Finally b≥1025 and b≡433 mod 5040 force b≥5473. The smallest admissible a above 1024 among the three classes is 3528, giving the numerical bound.

## Verification

Run `python3 pierpont_reduction.py` beside `pierpont_strips.py`, with assertions enabled. It regenerates and checks the full tree. The earlier finite check for small transverse exponents can be reproduced separately with `python3 pierpont_strips.py`. PierpontReduction.lean formally verifies proper-divisor descent, the complementary congruence and the quartic factorization. PierpontStrips.lean verifies geometric lifting and the strict last construction. Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The reported axioms are contained in propext, Classical.choice and Quot.sound. The finite tree is checked in Python, and the complete Pierpont case and the strict problem for arbitrary inputs remain open in this argument.
