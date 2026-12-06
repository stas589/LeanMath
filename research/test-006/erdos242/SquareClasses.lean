import PrimeRange

namespace ErdosStrausOrdered.SquareClasses

private theorem frac (p x y z : ℕ) (pp : 0<p) (xp : 0<x) (yp : 0<y) (zp : 0<z)
    (eq : 4*x*y*z=p*(x*y+x*z+y*z)) : (4/p:ℚ)=1/x+1/y+1/z := by
  field_simp [pp.ne',xp.ne',yp.ne',zp.ne']
  norm_cast
  nlinarith only [eq]

/-- A common squarefree factor D of the stripped denominator product.
The algebra is valid even when D is not squarefree. -/
theorem direct (p s D a b c : ℕ) (dp : 0<D) (ap : 0<a) (ab : a<b)
    (lt : s<p) (shift : 4*(D*a*b)=p+s) (sum : s*c=a+b) :
    Sol p (D*a*b) (p*D*a*c) (p*D*b*c) ∧
      (D*a*b)*(p*D*a*c)*(p*D*b*c)=D*(p*D*a*b*c)^2 := by
  have bp : 0<b := by omega
  have cp : 0<c := by by_contra! h; simp [show c=0 by omega] at sum; omega
  have pp : 0<p := by omega
  have bc : b<p*c := by nlinarith only [sum,Nat.mul_lt_mul_of_pos_right lt cp,ap]
  have eq : 4*D*a*b*c=p*c+a+b := by nlinarith only [congrArg (·*c) shift,sum]
  refine ⟨⟨by positivity,?_,?_,frac _ _ _ _ pp (by positivity) (by positivity) (by positivity) ?_⟩,by ring⟩
  · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_lt_mul_of_pos_left bc (Nat.mul_pos dp ap)
  · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_lt_mul_of_pos_left ab (by positivity : 0<p*D*c)
  · nlinarith only [congrArg (·*(p^2*D^2*a*b*c)) eq]

theorem inverse (p s D a b c : ℕ) (dp : 0<D) (ap : 0<a) (bp : 0<b)
    (lt : s<p) (shift : 4*(D*a*b)=p+s) (sum : s*c=p*b+a) :
    Sol p (D*a*b) (D*a*c) (p*D*b*c) ∧
      (D*a*b)*(D*a*c)*(p*D*b*c)=p*D*(D*a*b*c)^2 := by
  have pp : 0<p := by omega
  have cp : 0<c := by by_contra! h; simp [show c=0 by omega] at sum; omega
  have bc : b<c := by
    by_contra! h
    have := Nat.mul_le_mul_left s h
    nlinarith only [this,sum,Nat.mul_lt_mul_of_pos_right lt bp,ap]
  have al : a≤D*a*b := calc
    a = 1*a*1 := by simp
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ dp) bp
  have ax : a<p*b := by
    have := Nat.mul_le_mul_left p bp
    omega
  have eq : 4*D*a*b*c=p*c+p*b+a := by nlinarith only [congrArg (·*c) shift,sum]
  refine ⟨⟨by positivity,?_,?_,frac _ _ _ _ pp (by positivity) (by positivity) (by positivity) ?_⟩,by ring⟩
  · exact Nat.mul_lt_mul_of_pos_left bc (Nat.mul_pos dp ap)
  · simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_lt_mul_of_pos_left ax (Nat.mul_pos dp cp)
  · nlinarith only [congrArg (·*(p*D^2*a*b*c)) eq]

#print axioms direct
#print axioms inverse
end ErdosStrausOrdered.SquareClasses
