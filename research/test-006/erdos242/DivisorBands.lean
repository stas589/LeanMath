import Mathlib

namespace ErdosStrausOrdered.DivisorBands

/-- Complementary odd factors of a number 3 modulo 8 fall into
paired residue classes, including 7 with 5. -/
theorem complementary (N a b : ℕ) (fact : a*b=N) (res : N%8=3) :
    (a%8=7 ↔ b%8=5) ∧ (a%8=1 ↔ b%8=3) := by
  have small := congrArg (·%8) fact
  rw [Nat.mul_mod,res] at small
  have tab : ∀ i j : Fin 8, (i.val*j.val)%8=3 →
    ((i.val=7 ↔ j.val=5) ∧ (i.val=1 ↔ j.val=3)) := by decide
  exact tab ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ small

/-- The two rows of modulus eight never return the same gcd. -/
theorem lower_rows_disjoint (p q : ℕ) (r : q%8=7) (h : q ∣ p+2) :
    ¬ q ∣ 2*p+1 := by
  intro j
  have H := Nat.dvd_sub (dvd_mul_of_dvd_right h 2) j
  have eq : 2*(p+2)-(2*p+1)=3 := by omega
  rw [eq] at H
  have := Nat.le_of_dvd (by decide : 0<3) H
  omega

/-- A common divisor q of two distinct primitive linear forms must divide
the fixed determinant. -/
theorem collision (p a c b d q : ℤ) (h : q ∣ p*a+c) (j : q ∣ p*b+d) :
    q ∣ a*d-b*c := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := j
  exact ⟨a*n-b*m,by linear_combination a*hn-b*hm⟩

#print axioms complementary
#print axioms lower_rows_disjoint
#print axioms collision
end ErdosStrausOrdered.DivisorBands
