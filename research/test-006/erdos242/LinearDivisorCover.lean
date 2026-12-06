import GlobalRatioCover

namespace ErdosStrausOrdered.Ratios

/-- Eliminate both b and the complementary divisor t from the direct branch
by factoring kp+a. For fixed k and a, q determines b and m. -/
theorem direct_linear (p a b k m : ℕ) (ap : 0<a) (bp : 0<b) (kp : 0<k) (mp : 0<m) :
    (∃ t : ℕ, a+b=k*t ∧ p+t=4*a*b*m) ↔
    ∃ q : ℕ, b*q=k*p+a ∧ q+1=4*a*k*m := by
  have large : 0<4*a*k*m := by positivity
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨4*a*k*m-1,?_,by omega⟩
    have e : 4*a*k*m-1+1=4*a*k*m := by omega
    nlinarith only [congrArg (b*·) e,congrArg (k*·) he,ht]
  · rintro ⟨q,hq,hm⟩
    have eq : k*(4*a*b*m)=k*p+(a+b) := by
      nlinarith only [congrArg (b*·) hm,hq]
    have h : p<4*a*b*m := by
      by_contra! h
      have := Nat.mul_le_mul_left k h
      omega
    refine ⟨4*a*b*m-p,?_,by omega⟩
    have d : 4*a*b*m-p+p=4*a*b*m := by omega
    nlinarith only [congrArg (k*·) d,eq]

/-- The inverse branch is a factorization of pa+k. -/
theorem inverse_linear (p a b k m : ℕ) (kp : 0<k)
    (ck : k.Coprime p) :
    (∃ t : ℕ, a+b=k*t ∧ 1+p*t=4*a*b*m) ↔
    ∃ q : ℕ, b*q=p*a+k ∧ q+p=4*a*k*m := by
  constructor
  · rintro ⟨t,ht,he⟩
    have eq : b*(4*a*k*m)=b*p+(p*a+k) := by
      nlinarith only [congrArg (k*·) he,congrArg (p*·) ht]
    have h : p<4*a*k*m := by
      by_contra! h
      have := Nat.mul_le_mul_left b h
      omega
    have d : 4*a*k*m-p+p=4*a*k*m := by omega
    exact ⟨4*a*k*m-p,by nlinarith only [congrArg (b*·) d,eq],d⟩
  · rintro ⟨q,hq,hm⟩
    have eq : p*(a+b)+k=k*(4*a*b*m) := by
      nlinarith only [hq,congrArg (b*·) hm]
    have div : k ∣ p*(a+b) := (Nat.dvd_add_iff_left (dvd_refl k)).mpr
      (eq ▸ dvd_mul_right ..)
    obtain ⟨t,ht⟩ := ck.dvd_of_dvd_mul_left div
    refine ⟨t,ht,Nat.eq_of_mul_eq_mul_left kp ?_⟩
    nlinarith only [eq,congrArg (p*·) ht]

/-- In the inverse factorization the divisor q is the actual first shift.
The first two ordered denominators have ratio a:b. -/
theorem inverse_shift_triple (p a b k m q : ℕ) (ap : 0<a) (ab : a<b)
    (kp : 0<k) (kr : k<p*a) (mp : 0<m)
    (hq : b*q=p*a+k) (hm : q+p=4*a*k*m) :
    Sol p (a*k*m) (b*k*m) (p*a*b*m) ∧ 4*(a*k*m)=p+q := by
  have pp : 0<p := by by_contra! h; simp [show p=0 by omega] at kr
  have bp : 0<b := by omega
  have xy := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ab kp) mp
  have yz := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right kr bp) mp
  refine ⟨⟨by positivity,xy,by nlinarith only [yz],?_⟩,by nlinarith only [hm]⟩
  push_cast
  field_simp
  norm_cast
  nlinarith only [congrArg (b*·) hm,hq]

#print axioms inverse_shift_triple
#print axioms direct_linear
#print axioms inverse_linear
end ErdosStrausOrdered.Ratios
