import Mathlib

namespace ErdosStrausOrdered.EndpointFailures

/-- If every prime factor splits, every divisor has character one,
including divisors of powers of the input. -/
theorem divisor_character (χ : ℕ →* ℤ) (N k d : ℕ) (np : 0<N)
    (split : ∀ q : ℕ, q.Prime → q ∣ N → χ q=1) (div : d ∣ N^k) : χ d=1 := by
  have lemma' (w : ℕ) : 0<w → (∀ q : ℕ, q.Prime → q ∣ w → χ q=1) → χ w=1 := by
    induction w using Nat.recOnMul with
    | zero => omega
    | one => simp
    | prime p hp =>
      intro _ cond
      exact cond p hp (dvd_refl _)
    | mul a b ha hb =>
      intro pos cond
      rw [map_mul,ha (Nat.pos_of_mul_pos_right pos) (fun q h d => cond q h
        (d.trans (dvd_mul_right ..))),hb (Nat.pos_of_mul_pos_left pos) (fun q h d => cond q h
        (d.trans (dvd_mul_left ..))),mul_one]
  have dp : 0<d := Nat.pos_of_dvd_of_pos div (pow_pos np _)
  exact lemma' d dp fun q prime dq => split q prime (prime.dvd_of_dvd_pow (dq.trans div))

/-- The last-denominator input is a square unit at its odd modulus. -/
theorem last_square (s p B : ℕ) (h : 4*B=s*p+1) :
    (4:ZMod s)*B=1 := by simpa using congrArg (Nat.cast : ℕ → ZMod s) h

/-- The height input is one modulo 4L whenever L divides the height. -/
theorem height_one (h p L : ℕ) (d : L ∣ h) :
    (4*h*p+1 : ℕ) ≡ 1 [MOD 4*L] := by
  obtain ⟨a,rfl⟩ := d
  have eq : 4*(L*a)*p+1=(4*L)*(a*p)+1 := by ring
  simp [eq,Nat.ModEq]

#print axioms divisor_character
#print axioms last_square
#print axioms height_one
end ErdosStrausOrdered.EndpointFailures
