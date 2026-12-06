import PrimeRange

namespace ErdosStrausOrdered.FixedExcess

/-- At fixed excess, integrality of the third denominator is a square
divisibility condition on either of the first two denominators. -/
theorem square_test (p r A B : ℕ) (unit : r.Coprime p)
    (eq : 4*A*B=p*(A+B)+r) : r ∣ A*B ↔ r ∣ A^2 := by
  constructor
  · intro div
    have d4 : r ∣ 4*A*B := by simpa [Nat.mul_assoc] using dvd_mul_of_dvd_right div 4
    rw [eq] at d4
    have sum := unit.dvd_of_dvd_mul_left ((Nat.dvd_add_left (dvd_refl r)).1 d4)
    apply (ZMod.natCast_eq_zero_iff ..).1
    have s := (ZMod.natCast_eq_zero_iff ..).2 sum
    have h := (ZMod.natCast_eq_zero_iff ..).2 div
    push_cast at *
    linear_combination (A : ZMod r)*s-h
  · intro div
    apply unit.dvd_of_dvd_mul_left
    apply (ZMod.natCast_eq_zero_iff ..).1
    have e := congrArg (Nat.cast : ℕ → ZMod r) eq
    have h := (ZMod.natCast_eq_zero_iff ..).2 div
    push_cast at *
    simp only [ZMod.natCast_self,add_zero] at e
    linear_combination -(A : ZMod r)*e+(4*B-p : ZMod r)*h

/-- A factor pair parametrizes a strict triple as soon as the square test passes. -/
theorem build (p r A B f h : ℕ) (rp : 0<r) (pr : r<p) (unit : r.Coprime p)
    (ap : 0<A) (ab : A<B) (fa : p+f=4*A) (hb : p+h=4*B)
    (pair : f*h=p^2+4*r) (sq : r ∣ A^2) :
    ∃ C : ℕ, Sol p A B C ∧ r*C=p*A*B := by
  have eq : 4*A*B=p*(A+B)+r := by
    nlinarith only [pair,congrArg (·*h) fa,congrArg (·*(4*A)) hb,
      congrArg (p * ·) fa,congrArg (p * ·) hb]
  obtain ⟨v,hv⟩ := (square_test _ _ _ _ unit eq).2 sq
  have bp : 0<B := by omega
  have pp : 0<p := by omega
  have vp : 0<v := by
    by_contra! h
    have positive := Nat.mul_pos ap bp
    simp [show v=0 by omega] at hv
    omega
  have big : B<p*v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    have h := Nat.mul_lt_mul_of_pos_right pr bp
    have q := Nat.mul_le_mul_right p (Nat.mul_le_mul_right B (show 1≤A by omega))
    nlinarith only [hv,h,q,congrArg (p * ·) hv]
  refine ⟨p*v,⟨ap,ab,big,?_⟩,by nlinarith only [congrArg (p * ·) hv]⟩
  push_cast
  field_simp
  norm_cast
  nlinarith only [congrArg (·*v) eq,hv]

/-- The gcd of all three denominators in normalized fixed-excess coordinates. -/
theorem triple_gcd (p m k a b : ℕ) (cop : a.Coprime b) (away : k.Coprime (p*a*b)) :
    ((m*k*a).gcd (m*k*b)).gcd (m*(p*a*b))=m := by
  rw [Nat.gcd_mul_left,show a.gcd b=1 from cop,Nat.mul_one,Nat.gcd_mul_left,
    show k.gcd (p*a*b)=1 from away,Nat.mul_one]

#print axioms square_test
#print axioms build
#print axioms triple_gcd
end ErdosStrausOrdered.FixedExcess
