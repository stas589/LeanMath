import OrderedFactors

namespace ErdosStrausOrdered

private theorem fixed_one_sided (p x s : ℕ) (hp : 0<p) (hx : 0<x) (hs : 2<s)
    (sn : s<p) (shift : 4*x=p+s) (unit : IsUnit ((p*x:ℕ) : ZMod s)) :
    (∃ y z, Sol p x y z) ↔ ∃ d : ℕ, d ∣ (p*x)^2 ∧ ((d:ZMod s) = -(p*x:ℕ)) := by
  rw [fixed_first p x s hp hx (by omega) shift]
  constructor
  · rintro ⟨d,e,f,_,_,hd,_⟩
    refine ⟨d,⟨e,f.symm⟩,?_⟩
    have := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast at *
    linear_combination this
  · rintro ⟨d,⟨e,f⟩,hd⟩
    let b := p*x
    change (d:ZMod s) = -(b:ℕ) at hd
    change b^2=d*e at f
    have mod : (b:ZMod s)^2=d*e := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod s) f
    have he : (e:ZMod s) = -(b:ℕ) := by
      apply unit.mul_left_cancel
      change (b:ZMod s)*e=b*(-b)
      rw [hd] at mod
      linear_combination mod
    have dvd {v : ℕ} (h : (v:ZMod s) = -(b:ℕ)) : s ∣ b+v := by
      apply (ZMod.natCast_eq_zero_iff ..).1
      push_cast
      linear_combination h
    have ne : d≠e := by
      rintro rfl
      have eq : d=b := (Nat.pow_left_inj (by decide : 2≠0)).1 (by simpa [pow_two] using f.symm)
      rw [eq] at hd
      have z : (2:ZMod s)=0 := by
        apply unit.mul_left_cancel
        change (b:ZMod s)*2=b*0
        linear_combination hd
      have bad := (ZMod.natCast_eq_zero_iff 2 s).1 z
      exact Nat.not_dvd_of_pos_of_lt (by decide) hs bad
    have low := Nat.mul_lt_mul_of_pos_right sn hx
    change s*x<b at low
    change ∃ d e, d*e=b^2 ∧ d<e ∧ s*x<b+d ∧ s ∣ b+d ∧ s ∣ b+e
    rcases lt_or_gt_of_ne ne with de|ed
    · exact ⟨d,e,f.symm,de,by omega,dvd hd,dvd he⟩
    · exact ⟨e,d,by simpa [mul_comm] using f.symm,ed,by omega,dvd he,dvd hd⟩

/-- Eliminate p completely from the divisor search for a prescribed first
denominator. Only divisors of x squared are needed, with two target residues. -/
theorem two_targets (p x s : ℕ) (hp : p.Prime) (hs : 2<s) (sn : s<p)
    (shift : 4*x=p+s) :
    (∃ y z, Sol p x y z) ↔ ∃ d : ℕ, d ∣ x^2 ∧ (s ∣ x+d ∨ s ∣ 1+4*d) := by
  have hx : 0<x := by omega
  have up : IsUnit (p:ZMod s) := (ZMod.isUnit_iff_coprime ..).2
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) sn))
  have px : (4:ZMod s)*x=p := by
    have h := congrArg (Nat.cast : ℕ → ZMod s) shift
    simpa using h
  have ux : IsUnit (x:ZMod s) := isUnit_of_mul_isUnit_right (px ▸ up : IsUnit ((4:ZMod s)*x))
  have ub : IsUnit ((p*x:ℕ):ZMod s) := by simpa using up.mul ux
  rw [fixed_one_sided p x s hp.pos hx hs sn shift ub]
  constructor
  · rintro ⟨D,hd,hmod⟩
    rw [mul_pow] at hd
    obtain ⟨a,d,ad,dd,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨k,kb,rfl⟩ := (Nat.dvd_prime_pow hp).1 ad
    push_cast at hmod
    interval_cases k
    · obtain ⟨e,he⟩ := dd
      have de := congrArg (Nat.cast : ℕ → ZMod s) he
      push_cast at de
      simp only [pow_zero,one_mul] at hmod
      refine ⟨e,⟨d,by simpa [mul_comm] using he⟩,Or.inr ?_⟩
      apply (ZMod.natCast_eq_zero_iff ..).1
      push_cast
      apply (ux.pow 2).mul_left_cancel
      rw [←px] at hmod
      linear_combination de + (e:ZMod s)*hmod
    · simp only [pow_one] at hmod
      refine ⟨d,dd,Or.inl ?_⟩
      apply (ZMod.natCast_eq_zero_iff ..).1
      push_cast
      apply up.mul_left_cancel
      linear_combination hmod
    · refine ⟨d,dd,Or.inr ?_⟩
      apply (ZMod.natCast_eq_zero_iff ..).1
      push_cast
      apply ux.mul_left_cancel
      have hh : (p:ZMod s)*d = -x := by
        apply up.mul_left_cancel
        linear_combination hmod
      rw [←px] at hh
      linear_combination hh
  · rintro ⟨d,dd,h|h⟩
    · refine ⟨p*d,?_,?_⟩
      · rw [mul_pow]; exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) dd
      · have z := (ZMod.natCast_eq_zero_iff ..).2 h
        push_cast at *
        linear_combination (p:ZMod s)*z
    · refine ⟨p^2*d,?_,?_⟩
      · rw [mul_pow]; exact Nat.mul_dvd_mul dvd_rfl dd
      · have z := (ZMod.natCast_eq_zero_iff ..).2 h
        push_cast at *
        linear_combination (p:ZMod s)*x*z - (p:ZMod s)*d*px

#print axioms two_targets
end ErdosStrausOrdered
