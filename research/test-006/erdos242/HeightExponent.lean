import HeightFactors

namespace ErdosStrausOrdered.HeightExponent

/-- A small factor q close to sqrt(p) controls the largest denominator
through an exact height identity. -/
theorem witness (p h q e A B : ℕ) (hp : 0<h)
    (pair : q*e=4*h*p+1) (less : q^2<4*h*p+1)
    (left : q+1=4*A) (right : e+1=4*B) (square : h ∣ A^2) :
    ∃ x : ℕ, Sol p x (p*A) (p*B) ∧ x*h=A*B ∧
      4*q*(p*B)=p*(4*h*p+1+q) := by
  have ap : 0<A := by omega
  have qe : q<e := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left q h,pair,less]
  have ord : A<B := by omega
  have eq : p*h+A+B=4*A*B := by
    nlinarith only [congrArg (·*(e+1)) left,congrArg ((4*A)*·) right,
      pair,left,right]
  obtain ⟨x,xe,sol⟩ := (HeightFactors.reconstruct p A B h ap ord hp eq).2 square
  exact ⟨x,sol,xe,by nlinarith only [congrArg (·*p) pair,congrArg (·*(q*p)) right]⟩

/-- The factor-hit probability at one q has Bernoulli variance at most
its mean. Disjoint hit residues collapse to a single indicator. -/
theorem variance_bound {ι : Type*} (I : Finset ι) (v : ι → ℝ) :
    ∑ i ∈ I, v i*(1-v i) ≤ ∑ i ∈ I, v i := by
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i)]

/-- A common prime factor larger than the tested heights forces their equality. -/
theorem shared_factor (q n h k : ℕ) (hq : h<q) (kq : k<q)
    (one : q ∣ 4*h*n+1) (two : q ∣ 4*k*n+1) : h=k := by
  have a := (ZMod.natCast_eq_zero_iff ..).2 one
  have b := (ZMod.natCast_eq_zero_iff ..).2 two
  push_cast at a b
  have eq : (h : ZMod q)=(k : ZMod q) := by
    linear_combination (h : ZMod q)*b-(k : ZMod q)*a
  have mod := (ZMod.natCast_eq_natCast_iff ..).1 eq
  simpa [Nat.ModEq,Nat.mod_eq_of_lt hq,Nat.mod_eq_of_lt kq] using mod

#print axioms shared_factor
#print axioms witness
#print axioms variance_bound
end ErdosStrausOrdered.HeightExponent
