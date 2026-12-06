import Mathlib

open Filter Polynomial Topology
namespace ErdosStrausOrdered.PolynomialRigidity

/-- Some denominator in a nonzero constant reciprocal sum has degree at most
that of the numerator. The assertion is applied after restriction to a line. -/
theorem degree_witness {ι : Type*} (I : Finset ι) (P : ℝ[X]) (F : ι → ℝ[X])
    (c : ℝ) (nz : c≠0)
    (eq : ∀ᶠ t : ℝ in atTop, ∑ i ∈ I, P.eval t / (F i).eval t = c) :
    ∃ i ∈ I, (F i).degree≤P.degree := by
  by_contra! h
  have lim : Tendsto (fun t : ℝ => ∑ i ∈ I, P.eval t / (F i).eval t) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum I fun i hi =>
      Polynomial.div_tendsto_atTop_zero_of_degree_lt (h i hi))
  have lc : Tendsto (fun _ : ℝ => c) atTop (𝓝 0) := lim.congr' eq
  exact nz (tendsto_nhds_unique tendsto_const_nhds lc)

/-- Clearing the last two unit fractions gives a product with prescribed factors. -/
theorem two_left {R : Type*} [CommRing R] (n P A B C : R)
    (eq : n*A*B*C=P*(A*B+A*C+B*C)) :
    ((n*A-P)*B-P*A)*((n*A-P)*C-P*A)=(P*A)^2 := by
  linear_combination (n*A-P)*eq

#print axioms degree_witness
#print axioms two_left
end ErdosStrausOrdered.PolynomialRigidity
