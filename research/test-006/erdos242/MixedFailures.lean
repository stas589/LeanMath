import Mathlib

namespace ErdosStrausOrdered.MixedFailures

/-- Two-sided vector sieve inequality when the factor sieves use disjoint
sets of primes. Inputs are zero-one indicators in the application. -/
theorem vector_lower (x y lx ux ly uy : ℝ)
    (xn : 0≤x) (yn : 0≤y) (xl : lx≤x) (xu : x≤ux) (yl : ly≤y) (yu : y≤uy) :
    lx*uy+ux*ly-ux*uy≤x*y := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr xu) (sub_nonneg.mpr yu),
    mul_nonneg (sub_nonneg.mpr xl) (le_trans yn yu),
    mul_nonneg (le_trans xn xu) (sub_nonneg.mpr yl)]

/-- Common roots of two affine inputs force divisibility of their
determinant, so only finitely many moduli need a separate local check. -/
theorem common_root (q p a b c d : ℤ)
    (first : q ∣ a*p+b) (second : q ∣ c*p+d) : q ∣ a*d-c*b := by
  obtain ⟨i,hi⟩ := first
  obtain ⟨j,hj⟩ := second
  exact ⟨a*j-c*i,by linear_combination a*hj-c*hi⟩

#print axioms vector_lower
#print axioms common_root
end ErdosStrausOrdered.MixedFailures
