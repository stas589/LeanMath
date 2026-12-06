import Mathlib

open Polynomial
namespace ErdosStrausOrdered.AngularRigidity

/-- After multiplying a real Laurent polynomial by X^d, its constant
coefficient is nonzero. A positive constant reciprocal sum forces every
shift d to vanish if the zero-shift terms are constant. -/
theorem no_poles {ι : Type*} (I : Finset ι) (d : ι → ℕ) (B : ι → ℂ[X])
    (w : ι → ℝ) (c : ℂ) (pos : ∀ i ∈ I, 0<w i)
    (atOne : ∀ i ∈ I, (B i).eval 1=(w i : ℂ))
    (units : ∀ i ∈ I, (B i).eval 0≠0)
    (constants : ∀ i ∈ I, d i=0 → (B i).eval 0=(w i : ℂ))
    (identity : ∀ z : ℂ, (∀ i ∈ I, (B i).eval z ≠ 0) →
      ∑ i ∈ I, z^(d i)/(B i).eval z = c) : ∀ i ∈ I, d i=0 := by
  classical
  have one := identity 1 (by
    intro i hi
    rw [atOne i hi]
    exact_mod_cast (pos i hi).ne')
  have zero := identity 0 units
  let full (i : ι) : ℝ := 1/w i
  let partialSum (i : ι) : ℝ := if d i=0 then full i else 0
  have top : (∑ i ∈ I, (full i : ℂ))=c := by
    refine (Finset.sum_congr rfl fun i hi => ?_).trans one
    simp [full,atOne i hi]
  have bot : (∑ i ∈ I, (partialSum i : ℂ))=c := by
    refine (Finset.sum_congr rfl fun i hi => ?_).trans zero
    by_cases h : d i=0
    · simp [partialSum,full,h,constants i hi h]
    · simp [partialSum,h]
  have eq : ∑ i ∈ I, partialSum i = ∑ i ∈ I, full i := by
    exact_mod_cast bot.trans top.symm
  intro i hi
  by_contra h
  have positive (j) (hj : j ∈ I) : 0<full j := one_div_pos.mpr (pos j hj)
  have strict : ∑ j ∈ I, partialSum j < ∑ j ∈ I, full j := by
    apply Finset.sum_lt_sum
    · intro j hj
      dsimp [partialSum]
      split_ifs <;> first | exact le_rfl | exact (positive j hj).le
    · exact ⟨i,hi,by simpa [partialSum,h] using positive i hi⟩
  exact strict.ne eq

#print axioms no_poles
end ErdosStrausOrdered.AngularRigidity
