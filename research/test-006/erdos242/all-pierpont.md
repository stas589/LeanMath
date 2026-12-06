# Strict Erdős–Straus decompositions for all shifted 3-smooth integers

**Theorem.** For every pair of nonnegative integers a,b with a+b>0, the number

    N = 1 + 2^a 3^b

has positive integers x<y<z satisfying 4/N=1/x+1/y+1/z. In particular this proves the strict assertion for every Pierpont prime greater than 2 (OEIS A005109). The result also includes all composite inputs of the displayed form.

## Closing the last three exponent classes

The three-class reduction in pierpont-reduction.md shows that a least counterexample must have (a,b) congruent modulo 5040 to (1008,433), (3528,433), or (4788,433). Its proof uses odd-power descent, integer factor certificates, and a finite covering of the exponent lattice. Its boundary argument is in pierpont-strips.md. Here are explicit solutions for all three classes, including their first representatives.

For a row take the positive constants s,f,z₀ and exponents i,j from the table. The symbol z₀ denotes a fixed factor used in the certificate. Set M=4fs.

| a mod 5040 | b mod 5040 | s | f | z₀ | i | j | N mod M |
|---:|---:|---:|---:|---:|---:|---:|---:|
|1008|433|3,534,527|4,368|2,548|0|1|25,727,811,841|
|3528|433|1,263|3,441,172|362|1|2|4,886,462,977|
|4788|433|30,135|898,414|103,499|1|0|55,590,234,529|

Write t=(N+s)/(4f), m=ft, and put

    D = z₀ t^i N^j,       E = (f²/z₀) t^(2−i) N^(2−j).

The three denominators are

    m,       (Nm+min(D,E))/s,       (Nm+max(D,E))/s.

To verify the table it suffices to do three modular exponentiations per row. The displayed residue r for N agrees at the initial exponent pair, after adding 5040 to the first exponent, and after adding 5040 to the second. Multiplying N−1 by either 2^5040 or 3^5040 therefore preserves the residue throughout the row.

At N=r, exact integer arithmetic gives 4f dividing r+s, z₀ dividing f², s dividing both Nm+D and Nm+E, and s not dividing 2Nm. The first two facts make t,D,E integral. Replacing r by r+Mk increases t by sk, so all three checks modulo s persist. The product DE=(Nm)². Hence D=E would force D=Nm and s dividing 2Nm. Both larger denominators exceed m because N≥r>s. Finally, if y and z denote these two quotients, multiplying (sy−Nm)(sz−Nm)=(Nm)² gives syz=Nm(y+z). Together with 4m=N+s this proves the stated identity.

All possible least counterexamples have now been removed. The descent in the reduction is valid for composite inputs because a strict triple scales from any proper divisor greater than 2.

## Independent reproduction

Run `python3 all_pierpont.py` from this directory. The program regenerates the boundary cover and the two-dimensional reduction, checks the three closing certificates and reconstructs 268 additional triples, checking their strict order and exact integer identities. To print a particular triple, run `python3 all_pierpont.py a b` with integer exponents.

AllPierpont.lean proves each closing class for every pair of progression indices. For example, class_1008 asserts the existence of a strict rational decomposition at every 1+2^(1008+5040u)3^(433+5040v). The other two theorems have the same quantifiers. Lean 4.36.0 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 reports only propext, Classical.choice and Quot.sound. The finite coverage leading to those classes is verified in Python. The theorem concerns shifted 3-smooth integers. A proof for every N>2 is still missing.
