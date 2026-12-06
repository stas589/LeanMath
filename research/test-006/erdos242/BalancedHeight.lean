import Mathlib

namespace ErdosStrausOrdered.BalancedHeight

/-- Both sides of the factorization have the same negative-unit
congruence whenever the prescribed modulus divides the height modulus. -/
theorem complementary_class (d e h p m : ℤ)
    (pair : d*e=4*h*p+1) (hm : m ∣ 4*h) (dm : m ∣ d+1) :
    m ∣ e+1 := by
  obtain ⟨i,hi⟩ := hm
  obtain ⟨j,hj⟩ := dm
  exact ⟨j*e-i*p, by linear_combination hj*e-hi*p-pair⟩

/-- Sieve roots for the factor and the prime input are disjoint. -/
theorem factor_input_coprime (d e h p : ℕ) (pair : d*e=4*h*p+1) :
    Nat.Coprime e p := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have h₁ : e.gcd p ∣ d*e := dvd_mul_of_dvd_right (Nat.gcd_dvd_left e p) d
  have h₂ : e.gcd p ∣ 4*h*p := dvd_mul_of_dvd_right (Nat.gcd_dvd_right e p) (4*h)
  rw [pair, Nat.dvd_add_right h₂] at h₁
  exact Nat.eq_one_of_dvd_one h₁

#print axioms complementary_class
#print axioms factor_input_coprime
end ErdosStrausOrdered.BalancedHeight
