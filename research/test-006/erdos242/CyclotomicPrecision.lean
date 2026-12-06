import Mathlib

open Polynomial

namespace ErdosStrausOrdered.CyclotomicPrecision

/-- Attaching a new prime to the index inverts its cyclotomic residue
when the prime power of the argument vanishes. -/
theorem tag {R : Type*} [CommRing R] (x : R) {n r : ℕ} (hn : 1<n)
    (prime : Nat.Prime r) (cop : ¬r ∣ n) (nil : x^r=0) :
    eval x (cyclotomic (n*r) R) * eval x (cyclotomic n R) = 1 := by
  rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul prime cop,
    expand_eval, nil, ← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero R hn]

/-- Two successive inversions in a commutative ring restore the old value. -/
theorem two_tags {R : Type*} [CommRing R] (a b c : R)
    (first : b*a=1) (second : c*b=1) : c=a := by
  calc c = c*(b*a) := by rw [first,mul_one]
       _ = (c*b)*a := by ring
       _ = a := by rw [second,one_mul]

/-- The gap to a lower product of two odd factors is the overshoot in
rounding the square root of the difference from the central square. -/
theorem lower_product_gap (x a b E : ℤ)
    (center : a^2=x+E) (up : E≤b^2) (prev : (b-2)^2<E) :
    0 ≤ x-(a-b)*(a+b) ∧ x-(a-b)*(a+b)<4*b := by
  constructor <;> nlinarith

#print axioms tag
#print axioms two_tags
#print axioms lower_product_gap
end ErdosStrausOrdered.CyclotomicPrecision
