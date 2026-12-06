# Allowing arbitrary fourth-power factors in the shifted 3-smooth construction

There is an explicit 456-digit positive integer M with the following property. Let a,b be nonnegative integers with a+b>0. Put g=gcd(a,b) and let d be the largest divisor of g whose prime factors belong to {3,5,7}, with d=1 allowed. For every positive U≡1 modulo M, the integer

    N = 1+2^a 3^b U^(4d)

has a strict Erdős–Straus decomposition. In particular **when a and b are coprime the extra factor is an arbitrary fourth power of an integer in this progression**. The result includes composite N. The fourth-power factor may introduce arbitrarily many different prime divisors into N−1: impose as many conditions U≡0 mod q as desired at distinct primes q not dividing M and use the Chinese remainder theorem.

There is also a fixed-exponent prime version: for all such a,b,U, every **prime** N=1+2^a 3^b U^420 has a strict decomposition. Both versions also allow U=V^φ(M) for every V coprime to M, by Euler's theorem. Neither version assumes infinitude of the prime values.

## Transporting the finite proof

Take the covering for all shifted 3-smooth integers in all-pierpont.md. Its ordinary endpoint, scaling and three final rows test residues at finite moduli. Take M divisible by all moduli actually used, so 1+2^a 3^b U^e has the same required residue as 1+2^a 3^b at every exponent e. The bounds on N are preserved because U≥1.

In a quartic row write c=2^(a mod 4)3^(b mod 4). The factorization N=1+c w⁴ persists with w=2^(a/4 rounded down)3^(b/4 rounded down)U^d. We include 4c−1 in M for every such row, so w has exactly the original residue at the shift. All choices of divisor and all strict inequalities remain valid. For the prime version use U^105 in place of U^d.

An ordinary descent row has q∈{3,5,7} dividing both exponents. In the first theorem q divides d. Put t=2^(a/q)3^(b/q)U^(4d/q). Then N=1+t^q and t+1 is a smaller divisor in the same family, since the divisor of gcd(a/q,b/q) supported on {3,5,7} is exactly d/q. A least counterexample is impossible in this row. In the prime version q divides 420 and the same odd-power factorization directly excludes primality.

## Boundaries and explicit modulus

The plane covering can be started as soon as both exponents are at least 12. For every ordinary leaf the verifier directly compares its required residue at the new minimum representatives to the residue used in the original reduction and checks both period steps. Quartic rows have an even fourth-power argument throughout this region. The maximum ordinary shift is 2500, while N≥1+6^12. The three exceptional rows retain their original explicit formulas and periods for all their representatives.

To cover the remaining boundary, the program uses the period-720 rows with one exponent fixed below 12. In the only cubic boundary rule a=3 and 3 divides b; the new cube root still has residue 2 modulo 4. In the small rectangle 3≤a<12 and 2≤b<12 include N₀=1+2^a 3^b in M. The program checks a strict triple for N₀, and N is a multiple of N₀. The cases a=0,1,2 and b=0 are the elementary parity, modulus-3 and modulus-8 formulas in pierpont-strips.md. At b=1 the proof in generalized-proth.md uses residues modulo 5,7,11,61. When 4 divides a, its quartic argument becomes 2^(a/4)U^d (or 2^(a/4)U^105); it has the required residue modulo 11. All these elementary moduli divide M.

Precisely, start at 8·3·5·7·11·61. Take the lcm with the indicated small rectangle values, all boundary and plane scaling factors, the endpoint transport moduli and all quartic shifts encountered. For the last three classes include their full moduli 4fs. This gives

    498183932064473775931694934943921187893386607031725201789019826836214099165230525874245650235402045853642918635298190233807150583548654968754328326260333956681741743774499041953261029285274887357478681004202238576427313310948730961150152849202248541484611919791127668371828506183889931053238964422527057469046724611312970981784374060429982362727672298661098505092926403544968865511285446299125511774879969342091049005207926370769551026937405346827011328000

Run `python3 pierpont_multiplier.py` to regenerate the integer and check all 13,680 boundary rows, 15,058 ordinary or algebraic plane rows, and three closing rows. The script constructs 19 exact triples with U=M+1. PierpontMultiplier.lean checks modular transport, odd-power divisibility, and extraction of the quartic argument. The finite coverage and modulus calculation use Python integer arithmetic. The unconditional pointwise assertion at arbitrary N>2 is still open here.
