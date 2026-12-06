# One twelfth-power multiplier works at all pairs of exponents

Let M be the explicit 456-digit modulus in pierpont-multiplier.md. For any positive U≡1 (mod M) and any nonnegative a,b with a+b>0, the integer

    N = 1+2^a 3^b U^12

has positive integers x<y<z with 4/N=1/x+1/y+1/z. If 3 does not divide both a and b, the same statement holds with **U⁴**. These assertions include composite N. Taking U=1 gives every shifted 3-smooth integer, in particular every Pierpont prime greater than 2.

## The cubic input lemma

For every t>1 with 5 not dividing t, the strict conjecture holds at 1+t³. For odd t the input is even. For t≡2 modulo 4 scale a strict triple for t+1≡3 modulo 4. In the remaining case 4 divides t and N≡1 modulo 4. For t≡1,3,4 modulo 5 respectively, N is 2,3,0 modulo 5. The first two cases have the fixed first-endpoint certificates (s,d)=(3,5),(7,5) respectively, and the last scales from 5. When t≡2 modulo 5, use F=t²−t+1. It is 1 modulo 4 and 3 modulo 5, so (7,5) works for F. Multiplication by t+1 transfers the triple to N. PierpontCubes.lean verifies this lemma with the exact strict rational identity.

## Applying the lemma

Regenerate the two-dimensional tree, using an odd-power rule only if 3 divides both exponents and the current period. The complete finite verifier produces 1,600 cubic, 2,596 quartic, 5,888 scale, 1,661 last, 2,479 inverse, 728 direct, 106 complementary and the three already closed final rows. It rechecks each ordinary residue at the minimal representatives above 11 and after either period step. Every new transport modulus divides the same M. The boundary with either exponent below 12 uses the preceding proof. Its only cubic rule requires a=3 and 3 dividing b.

On a cubic row the twelfth-power input equals 1+t³ for t=2^(a/3)3^(b/3)U⁴. Here t>1 and 5 does not divide t since U≡1 modulo 5. Thus the cubic lemma handles even composite inputs without any recursion. If 3 does not divide both exponents, neither the plane nor the boundary can use a cubic row. All its other tests depend on fixed residues, on small-divisor scaling, or on a quartic argument. For exponent 4 or 12 that argument acquires the factor U or U³, respectively, and keeps the original residue. This proves both assertions.

Run `python3 pierpont_twelfth.py` beside the preceding scripts to regenerate the complete cover, check compatibility with M, and test the cubic construction on every 2≤t≤5000 with 5 not dividing t. Lean 4.36.0, mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The cubic lemma is verified by the Lean kernel, and the finite covering is verified by Python. The unrestricted strict Erdős–Straus statement remains open in this argument.
