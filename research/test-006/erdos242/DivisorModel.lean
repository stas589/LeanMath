import PrimeRange

open Finset
namespace ErdosStrausOrdered.DivisorModel

/-- Truncating a Boolean-lattice expansion at k costs at most this
combinatorial majorant on an input with n at least k selected primes. -/
theorem truncation (n k : ℕ) (kn : k≤n) :
    ∑ j ∈ range (k+1), 2^j*n.choose j ≤ 3^k*n.choose k := by
  calc
    _ ≤ ∑ j ∈ range (k+1), 2^j*(n.choose k*k.choose j) := by
      apply sum_le_sum
      intro j hj
      have jk : j≤k := by simpa using mem_range.mp hj
      rw [Nat.choose_mul jk]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega)))
    _ = (∑ j ∈ range (k+1), 2^j*k.choose j)*n.choose k := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      ring
    _ = _ := by
      have h := add_pow (2:ℕ) 1 k
      simpa using congrArg (·*n.choose k) h.symm

/-- Two distinct nonempty subsets have a pair of pivot coordinates
occurring separately, or one exclusively and one in both. The latter
pair map, including arbitrary fixed contributions, is a bijection. -/
def nestedPivot {G : Type*} [CommGroup G] (a b : G) : (G×G) ≃ (G×G) where
  toFun z := (z.1*a,(z.2*z.1)*b)
  invFun u := (u.1/a,(u.2/b)/(u.1/a))
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

/-- The factor 155=5*31 reaches a class missed by every prime factor. -/
theorem composite_witness : Sol 241 99 154 334026 ∧
    4*99*154-241*(99+154)=11 ∧ Nat.gcd (Nat.gcd 99 154) 334026=11 := by
  norm_num [Sol, Nat.gcd]

#print axioms composite_witness
#print axioms truncation
#print axioms nestedPivot
end ErdosStrausOrdered.DivisorModel
