import PrimeRange

namespace ErdosStrausOrdered.ExtremalDefect

/-- All defect primes 2 modulo 3 admit the equality construction.
The polynomial parametrization also works at composite inputs. -/
theorem attain (u v : ℕ) :
    let l := 3*u+2
    let a := 3*v+2
    let c := 12*u*v+8*u+8*v+4
    let p := 3*c+1
    let x := l*a
    let y := l*(c*a+v+1)
    let z := p*a*y
    Sol p x y z ∧ 4*x=p+3 ∧ 3*y=p*x+l ∧
        48*l*z=p*(p+3)*(p*(p+3)+4*l) := by
  dsimp only
  refine ⟨⟨by positivity,?_,?_,?_⟩,by ring,by ring,by ring⟩
  · apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    nlinarith [Nat.zero_le (u*v), Nat.zero_le (u*v^2), Nat.zero_le (v^2)]
  · exact lt_mul_of_one_lt_left (by positivity) (by nlinarith [Nat.zero_le (u*v^2),Nat.zero_le (v^2),Nat.zero_le (u*v)])
  · push_cast
    field_simp
    ring

#print axioms attain
end ErdosStrausOrdered.ExtremalDefect
