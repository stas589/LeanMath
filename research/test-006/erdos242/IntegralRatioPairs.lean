import GlobalRatioCover

namespace ErdosStrausOrdered.Ratios

/-- Two strict triples from each divisor q of p+1 congruent to 3 modulo 4. -/
theorem divisor_pair (p q : ℕ) (hp : p.Prime) (pr : p%24=1)
    (qr : q%4=3) (hd : q ∣ p+1) :
    let b := (p+1)/q
    let m := (q+1)/4
    let M := (p+q)/4
    Sol p (b*m) (p*m) (p*b*m) ∧ Sol p M (b*M) (p*b*M) := by
  dsimp only
  set b := (p+1)/q
  set m := (q+1)/4
  set M := (p+q)/4
  have eq : b*q=p+1 := Nat.div_mul_cancel hd
  have low := hp.two_le
  have mp : 0<m := by dsimp [m]; omega
  have Mp : 0<M := by dsimp [M]; omega
  have mb : 4*m=q+1 := by dsimp [m]; omega
  have Mb : 4*M=p+q := by dsimp [M]; omega
  have bb : 1<b := by
    by_contra! h
    interval_cases b <;> simp_all
    omega
  have bp : b<p := by nlinarith [Nat.mul_le_mul_left b (show 3≤q by omega)]
  have e : 4*b*m=p+b+1 := by nlinarith [congrArg (b*·) mb]
  have E : 4*b*M=p*b+p+1 := by nlinarith [congrArg (b*·) Mb]
  have pp := hp.pos
  have f (u v w : ℕ) (up : 0<u) (vp : 0<v) (wp : 0<w)
      (h : 4*u*v*w=p*(u*v+u*w+v*w)) :
      (4/p:ℚ)=1/u+1/v+1/w := by
    field_simp
    exact_mod_cast (by nlinarith only [h] : 4*u*v*w=p*((v+u)*w+u*v))
  constructor
  · refine ⟨by positivity,by gcongr,?_,f _ _ _ (by positivity) (by positivity) (by positivity) ?_⟩
    · nlinarith [Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left bb pp) mp]
    · linear_combination p*b*m^2*(p*e)
  · refine ⟨Mp,?_,?_,f _ _ _ Mp (by positivity) (by positivity) ?_⟩
    · simpa using Nat.mul_lt_mul_of_pos_right bb Mp
    · nlinarith [Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (show 1<p by omega) (by omega : 0<b)) Mp]
    · linear_combination p*b*M^2*E

#print axioms divisor_pair
end ErdosStrausOrdered.Ratios
