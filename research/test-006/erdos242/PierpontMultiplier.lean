import Mathlib.Tactic

namespace ErdosStrausOrdered.Multiplier

theorem transport {M U : ℕ} (h : U ≡ 1 [MOD M]) (C e : ℕ) :
    1+C*U^e ≡ 1+C [MOD M] := by
  simpa using ((h.pow e).mul_left C).add_left 1

theorem odd_descent (U a b e q : ℕ) (odd : Odd q) :
    1+2^a*3^b*U^e ∣ 1+2^(a*q)*3^(b*q)*U^(e*q) := by
  rw [pow_mul,pow_mul,pow_mul,←mul_pow,←mul_pow]
  simpa [add_comm] using odd.nat_add_dvd_pow_add_pow (2^a*3^b*U^e) 1

private theorem split_four (p a : ℕ) : p^a=p^(a%4)*(p^(a/4))^4 := by
  conv_lhs => rw [←Nat.mod_add_div a 4]
  rw [pow_add,Nat.mul_comm 4,pow_mul]

theorem quartic_argument (a b U k : ℕ) :
    2^a*3^b*U^(4*k)=(2^(a%4)*3^(b%4))*(2^(a/4)*3^(b/4)*U^k)^4 := by
  calc 2^a*3^b*U^(4*k) =
       (2^(a%4)*(2^(a/4))^4)*(3^(b%4)*(3^(b/4))^4)*(U^k)^4 := by
          rw [←split_four,←split_four,←pow_mul,Nat.mul_comm k]
       _ = _ := by ring

#print axioms transport
#print axioms odd_descent
#print axioms quartic_argument
end ErdosStrausOrdered.Multiplier
