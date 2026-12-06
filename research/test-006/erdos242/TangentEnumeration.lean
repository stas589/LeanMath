import Mathlib

namespace ErdosStrausOrdered.TangentEnumeration

/-- Two linear equations recover both primitive coordinates once r,c and
the determinant d are fixed. -/
theorem recover (u v a b r c d : ℤ) (total : a+b=r*c) (det : v*a-u*b=d) :
    (u+v)*a=u*r*c+d ∧ (u+v)*b=v*r*c-d := by
  constructor
  · linear_combination u*total+det
  · linear_combination v*total-det

/-- Polynomial reconstruction at the attained boundary, over the rationals
to allow the signed offset i on either side. -/
theorem equality_reconstruct (p i : ℚ) (eq : 11*p=180*i^2-68*i+3) :
    let x := (p+i)/3
    let y := p+1-3*i
    let B := (15*p+1)/4
    4*x*y*B = p*B*(x+y)+x*y := by
  let x := (p+i)/3
  let y := p+1-3*i
  have tangent : 15*(4*x*y-p*(x+y))=x+y := by
    dsimp [x,y]
    linear_combination eq/3
  change 4*x*y*((15*p+1)/4)=p*((15*p+1)/4)*(x+y)+x*y
  linear_combination (p/4)*tangent

#print axioms recover
#print axioms equality_reconstruct
end ErdosStrausOrdered.TangentEnumeration
