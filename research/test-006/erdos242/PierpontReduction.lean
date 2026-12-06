import Mathlib.Tactic
import OrderedFactors

namespace ErdosStrausOrdered.PierpontReduction

/-- An odd common divisor of the exponents produces a smaller divisor in
the same two-generator family. -/
theorem descent (a b k : ℕ) (odd : Odd k) (large : 1<k) (nonzero : 0<a+b) :
    1+2^a*3^b ∣ 1+2^(a*k)*3^(b*k) ∧
    1+2^a*3^b < 1+2^(a*k)*3^(b*k) := by
  let t:=2^a*3^b
  have grow : 1<t := by
    dsimp [t]
    cases a with
    | zero =>
      simp only [pow_zero,one_mul]
      exact Nat.one_lt_pow (by omega) (by decide)
    | succ a =>
      rw [pow_succ]
      have h : 0<2^a := by positivity
      have j : 0<3^b := by positivity
      nlinarith
  rw [pow_mul,pow_mul,←mul_pow]
  change 1+t ∣ 1+t^k ∧ 1+t < 1+t^k
  constructor
  · simpa [add_comm] using odd.nat_add_dvd_pow_add_pow t 1
  · have := Nat.pow_lt_pow_right grow large
    simpa using this

/-- Complementary fixed-first divisors: checking the residue of e may be
easier than checking that of its large complement d. -/
theorem complementary (s n m d e : ℕ) (unit : Nat.Coprime s (4*e))
    (sh : 4*m ≡ n [MOD s]) (factors : d*e=m^2)
    (test : s ∣ n^2+4*e) : s ∣ 1+4*d := by
  apply unit.dvd_of_dvd_mul_left
  apply Nat.modEq_zero_iff_dvd.mp
  calc 4*e*(1+4*d) = (4*m)^2+4*e := by nlinarith [factors]
       _ ≡ n^2+4*e [MOD s] := (sh.pow 2).add_right _
       _ ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr test

theorem quartic_split (c w : ℕ) :
    let u:=2*w
    let A:=2*w^2+2*w+1
    let B:=w^2+(w-1)^2
    0<w → 4*(c*A*B)=c*u^4+4*c := by
  dsimp
  cases w with
  | zero => omega
  | succ w => intro _; simp; ring

#print axioms descent
#print axioms complementary
#print axioms quartic_split
end ErdosStrausOrdered.PierpontReduction
