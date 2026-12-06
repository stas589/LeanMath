# Strict Erdős–Straus decompositions in three unbounded strips of Pierpont exponents

**Theorem.** Let a,b be nonnegative integers, N=1+2^a 3^b>2. If

    min(a, b, |a−b|) ≤ 1024,

then there are integers 0<x<y<z with 4/N=1/x+1/y+1/z. This includes composite N. In particular every Pierpont prime outside the conclusion must have both exponents greater than 1024 and their difference greater than 1024 in absolute value. No assertion about infinitude of prime values is needed.

This is a computer-assisted covering proof. The two exponents can grow simultaneously throughout the entire diagonal strip. The bound 1024 specifies the number of transverse offsets tested. Each longitudinal certificate covers infinitely many exponents. The companion program reconstructs an exact triple on request.

## Integer certificates

At a first denominator m=(N+s)/4 with 2<s<N and d e=m², the following two rules suffice.

* If s divides 1+4d, take m, (Nm+e)/s, (Nm+N²d)/s. Both quotients are integers since Nm+e=(1+4d)e−sm and m+Nd=(1+4d)m−sd. The first quotient exceeds m, and e≤m²<N²d gives strict order. Multiplying the two differences from Nm after scaling the quotients by s gives (Nm)², which verifies the unit-fraction identity.
* If d is coprime to s and s divides m+d, it also divides m+e by cancellation in d(m+e)≡m(m+d) mod s. Also d≠e, since equality forces d=m and s divides 2d. Take m and the two integers N(m+d)/s, N(m+e)/s in increasing order. Both exceed m. The equality s/ m = 1/((m+d)/s)+1/((m+e)/s) follows by multiplying out.

At a last denominator Nm with 4m=sN+1, the same cancellation rule gives the first two denominators (m+d)/s, (m+e)/s in increasing order. Both are below Nm since each numerator is at most m+m² and 1+m<sN. In the program's last-denominator rows s divides 1+4d, which already gives m+d≡0 mod s and coprimality. The unit fractions now add to s/m+1/(Nm)=4/N. All denominators and comparisons are integral before the rational identity is used.

A scaling certificate gives q dividing N and an independently checked strict triple for q. Multiply the three denominators by N/q.

## How a finite row proves an infinite progression

Fix a ray with varying exponent i and base B=2,3, or 6. Its input has form 1+C B^i. For B=6, the fixed offset is a−b and the varying exponent is min(a,b). Write i=i₀+Pk. If the two values at i₀ and i₀+P agree modulo M, all later values on the row have that residue: their differences from 1 are obtained by repeated multiplication by B^P. This also holds when B is a nonunit.

The verifier uses the following local checks, independent of how each candidate was found. For a scale row it checks consecutive residues modulo q and multiplies out the triple for q. For a factor row it records f and verifies d divides f². It checks consecutive residues modulo 4f, or modulo 4 lcm(f,s) if the first direct rule must also propagate m+d≡0 mod s. At the initial residue it verifies f divides m, the required hit modulo s, and the bound N>s. This proves d divides m² and that the same certificate applies at every index in the row.

Initially i runs through all 720 representatives starting at 10. An unresolved row may be divided into k child rows of period kP, one for each index i₀+jP, 0≤j<k. A split succeeds only if every child validates. No primality assumptions enter the period or lifting argument.

## Boundary and algebraic rows

For even N=2h>2 use (h,h+1,h(h+1)). For N≡3 mod 4 put h=(N+1)/4 and use (h,Nh+1,Nh(Nh+1)). These handle a=0,1. For a=2 the first rule with s=3,d=2 applies. For b=0 and odd a, 3 divides N; for even a≥2, N≡2 mod 3 and ((N+1)/3,N,N(N+1)/3) works. For b=1 use the previously kernel-checked theorem three_times_power_of_two in GeneralizedProth.lean. The remaining small square 0≤a,b<10 is also checked by exact cross multiplication, omitting only N=2.

Three algebraic rows complete the modular cover.

* For a=3 and 3 dividing b, N=1+u³ with u=2·3^(b/3). Scale a strict decomposition for u+1≡3 mod 4 by u²−u+1.
* For a−b=3 and b a multiple of 3 on the large diagonal ray, take u=2·6^(b/3). Again N=1+u³. Here u+1≡1 mod 4 and u+1≡3 mod 5. Thus the first inverse rule s=7,d=5 works at u+1, and scaling finishes.
* For b−a=1 and 40 dividing a on the large ray, take u=6^(a/4). It is even and u≡1 mod 11 since 6^10≡1 mod 11. Now N=1+3u⁴ and (N+11)/4=3DE, where D=(u²+2u+2)/2 and E=(u²−2u+2)/2. Both are positive integers and 1+4D≡0 mod 11. Apply the first inverse rule with s=11,d=D.

## Reproduction and scope of verification

Run `python3 pierpont_strips.py` in this directory with ordinary Python 3 and assertions enabled. It tests all 2,947,680 initial progressions and verifies 2,948,297 terminal rows: 1,887,620 scaling rows, 510,738 first inverse rows, 161,075 first direct rows, 388,366 last-denominator rows, 480 cubic rows and 18 quartic rows. It also checks the 99 small inputs and 13 additional reconstructed triples by exact integer multiplication. For individual exponents use, for example, `python3 pierpont_strips.py 1440 1441`.

PierpontStrips.lean checks the periodic lifting lemma, square-divisor propagation, coprime cancellation with distinct factors, and the strict last-denominator construction in Lean 4.36.0 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Its reported axioms are contained in propext, Classical.choice and Quot.sound. The finite coverage computation is verified by the Python program. General Pierpont inputs outside the three strips, and the strict Erdős–Straus problem for arbitrary hard primes, remain open in this argument.
