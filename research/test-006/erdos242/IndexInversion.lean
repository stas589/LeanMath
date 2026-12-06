import Mathlib

namespace ErdosStrausOrdered.IndexInversion

/-- Two ordered solutions, with first normalized coordinates 5 and 6. -/
theorem witnesses (k : ℕ) :
    let p := 271320*k+54601
    let u := 13566*k+2731
    let b := 14280*k+2874
    let v := 15295*k+3078
    u < v ∧ 5*u < 5*b*u ∧ 5*b*u < p*b*u ∧
    6*v < 17*v ∧ 17*v < 102*p*v ∧
    4*(5*u)*(5*b*u)*(p*b*u) =
      p*((5*u)*(5*b*u)+(5*u)*(p*b*u)+(5*b*u)*(p*b*u)) ∧
    4*(6*v)*(17*v)*(102*p*v) =
      p*((6*v)*(17*v)+(6*v)*(102*p*v)+(17*v)*(102*p*v)) := by
  dsimp
  constructor
  · omega
  repeat' apply And.intro
  all_goals ring_nf <;> omega

/-- A competitor in the inverse normalization must pass this slope filter. -/
theorem slope (p a b c g : ℕ) (eqn : 4*g*a*b*c=p*(a+b)+c)
    (level : 23*p+1 ≤ 408*g) (small : 102*c < p) :
    23*a*b*c ≤ 102*(a+b) := by
  by_contra! h
  have hh : 102*(a+b)+1 ≤ 23*a*b*c := h
  have L := Nat.mul_le_mul_right (a*b*c) level
  have M := Nat.mul_le_mul_right p hh
  nlinarith [L,M,congrArg (fun t : ℕ => 102*t) eqn]

/-- Every solution in the progression satisfies the finite congruence filter. -/
theorem necessary (k a b c g : ℕ)
    (eqn : 4*g*a*b*c=(271320*k+54601)*(a+b)+c) :
    Nat.gcd (271320*(a+b)) (4*a*b*c) ∣ 54601*(a+b)+c := by
  let d := Nat.gcd (271320*(a+b)) (4*a*b*c)
  have L : d ∣ (4*a*b*c)*g := dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have M : d ∣ (271320*(a+b))*k := dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
  have E : (4*a*b*c)*g = (271320*(a+b))*k+(54601*(a+b)+c) := by
    linear_combination eqn
  rw [E] at L
  exact (Nat.dvd_add_right M).mp L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem finite_filter : ∀ a c : Fin 9, ∀ b : Fin 63,
    5 ≤ a.val*c.val → a.val*c.val ≤ 8 → a.val < b.val →
    23*a.val*b.val*c.val ≤ 102*(a.val+b.val) →
    Nat.gcd (271320*(a.val+b.val)) (4*a.val*b.val*c.val) ∣
      54601*(a.val+b.val)+c.val →
    a.val=6 ∧ b.val=17 ∧ c.val=1 := by decide +kernel

#print axioms witnesses
#print axioms slope
#print axioms necessary
#print axioms finite_filter
end ErdosStrausOrdered.IndexInversion
