# Ordered Erdős–Straus decompositions for every 3·2^m+1

For every integer m≥0, the number N=3·2^m+1 has positive integers x<y<z such that 4/N=1/x+1/y+1/z. More generally, the same is true of N=3b^m+1 for every b=46970j+2, j≥0, and every m≥0. The assertions include every prime input in these families; infinitude of their prime values is not used. Both universally quantified theorems are kernel-checked in GeneralizedProth.lean.

## Constructing the triples

One certificate works for composite and prime N alike. If 0<s<N, 4x=N+s, de=x² and s divides 1+4d, take

    y=(Nx+e)/s,       z=(Nx+N²d)/s.

Indeed Nx+e=(1+4d)e−sx and x+Nd=(1+4d)x−sd. Thus both quotients are integers; y>x because N>s, and z>y because e≤x²<N²d. The identity follows from (sy−Nx)(sz−Nx)=(Nx)². We may also scale the denominators of any known solution by a common positive integer to cover a multiple of its input.

The base b is even and is 2 modulo each of 5,7,11,61. At exponent zero the input is 4 with triple (2,3,6). At exponent one it is divisible by 7. At odd exponents ≥3 the input is 1 modulo 4 and either 0 or 2 modulo 5. At residue 2 use s=3,d=5, since 5 divides x and 3 divides 21. At residue 0 scale (2,4,20) for 5. For m twice an odd integer we have N≡3 modulo 5: use s=7,d=5 since 5 divides (N+7)/4 and 7 divides 21.

It remains to consider m=4k with k≥1. Put u=b^k. The Sophie Germain identity gives

    (N+11)/4 = 3AB,       A=(u²+2u+2)/2,       B=(u²−2u+2)/2.

Both A and B are positive integers since u is even. Each of A, B, 3AB, 9A²B and 9AB² divides (3AB)². Unless u≡±2 modulo 11, one of these divisors is 8 modulo 11 and gives s=11 (u is a unit modulo 11). The table shows the choice; changing the sign of u interchanges A and B.

| u mod 11 | 1 | 3 | 4 | 5 | −1 | −3 | −4 | −5 |
|---|---|---|---|---|---|---|---|---|
| d | A | B | 3AB | 9AB² | B | A | 3AB | 9A²B |

The remaining residues u≡±2 mean k≡1 modulo 5. For k≡1,6,11 modulo 15 respectively, N is 0 modulo 7, 0 modulo 61, or 6 modulo 7. Indeed N≡3·16^k+1 at 7 and 61, with 16³≡1 at 7 and 16^15≡1 at 61. In the first two cases scale the triples (2,15,210) for 7 and (16,326,159088) for 61. In the last case let s=7 and d=x=(N+7)/4, for which 4d+1=N+8 is divisible by 7. These cases cover all m.

The Lean theorems all_exponents and three_times_power_of_two assert existence, strict order and the exact rational identity for every pair of indices and for the base 2 respectively. The proof uses the previously checked fixed_first integer factor criterion. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; the reported axioms are propext, Classical.choice and Quot.sound. The companion script returns the three denominators and independently checked 1,205 input pairs by integer multiplication. This resolves the stated coefficient/base family; existence for an arbitrary hard prime is still open here.
