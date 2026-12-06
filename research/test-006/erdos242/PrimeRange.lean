import TwoTargets

namespace ErdosStrausOrdered

/-- For an odd prime input a strict triple always starts below p/2.
Strictness rules out the equal-denominator endpoint phenomenon. -/
theorem first_below_half (p x y z : ℕ) (hp : p.Prime) (po : 2<p) (sol : Sol p x y z) :
    2*x<p := by
  obtain ⟨xp,xy,yz,frac⟩ := sol
  have yp : 0<y := by omega
  have zp : 0<z := by omega
  have pp := hp.pos
  have xpQ : 0<(x:ℚ) := by exact_mod_cast xp
  have ypQ : 0<(y:ℚ) := by exact_mod_cast yp
  have zpQ : 0<(z:ℚ) := by exact_mod_cast zp
  have ppQ : 0<(p:ℚ) := by exact_mod_cast pp
  by_contra! lower
  have yl : y<p := by
    by_contra! py
    have xbound : (1:ℚ)/x ≤ 2/p := (div_le_div_iff₀ xpQ ppQ).2 (by exact_mod_cast (by omega : 1*p≤2*x))
    have ybound : (1:ℚ)/y ≤ 1/p := (div_le_div_iff₀ ypQ ppQ).2 (by exact_mod_cast (by omega : 1*p≤1*y))
    have zbound : (1:ℚ)/z < 1/p := (div_lt_div_iff₀ zpQ ppQ).2 (by exact_mod_cast (by omega : 1*p<1*z))
    have sum : (4:ℚ)/p=2/p+1/p+1/p := by ring
    linarith
  have px := Nat.not_dvd_of_pos_of_lt xp (by omega : x<p)
  have py := Nat.not_dvd_of_pos_of_lt yp yl
  have p4 : ¬ p ∣ 4 := by
    intro h
    rcases hp.dvd_mul.mp (show p ∣ 2*2 from h) with h|h <;>
      exact Nat.not_dvd_of_pos_of_lt (by decide) po h
  have frac' := frac
  field_simp at frac'
  norm_cast at frac'
  have eq : 4*x*y*z=p*(x*y+x*z+y*z) := by nlinarith
  have dz : p ∣ z := by
    have d := hp.dvd_mul.mp (show p ∣ 4*x*y*z from eq ▸ dvd_mul_right ..)
    exact d.resolve_left (by intro h; rcases hp.dvd_mul.mp h with h|h
                             · exact (hp.dvd_mul.mp h).elim p4 px
                             · exact py h)
  obtain ⟨k,hk⟩ := dz
  have kp : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have neweq : (4*k)*(x*y)=x*y+p*k*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left pp
    rw [hk] at eq
    nlinarith
  let t := 4*k-1
  have oft : 4*k=t+1 := by dsimp [t]; omega
  have prod : t*(x*y)=p*(k*(x+y)) := by rw [oft] at neweq; nlinarith
  have dt := (hp.dvd_mul.mp (show p ∣ t*(x*y) from prod ▸ dvd_mul_right ..)).resolve_right
    (fun h => (hp.dvd_mul.mp h).elim px py)
  have small := Nat.le_of_dvd (show 0<t by dsimp [t]; omega) dt
  have zb : p*(p+1)≤4*z := by
    have h := Nat.mul_le_mul_left p (show p+1≤4*k by omega)
    rw [hk]; nlinarith
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have p1 : 0<(p:ℚ)+1 := by positivity
  have xb : (1:ℚ)/x ≤ 2/(p+1) := (div_le_div_iff₀ xpQ p1).2 (by exact_mod_cast (by omega : 1*(p+1)≤2*x))
  have yb : (1:ℚ)/y < 2/(p+1) := (div_lt_div_iff₀ ypQ p1).2 (by exact_mod_cast (by omega : 1*(p+1)<2*y))
  have zbound : (1:ℚ)/z ≤ 4/(p*(p+1)) :=
    (div_le_div_iff₀ zpQ (mul_pos ppQ p1)).2 (by simpa using (show (p:ℚ)*(p+1)≤4*z by exact_mod_cast zb))
  have total : (4:ℚ)/p=2/(p+1)+2/(p+1)+4/(p*(p+1)) := by field_simp; ring
  linarith

/-- Exact coverage of the entire strict conjecture at any hard prime by
a bounded search over shifts and the two divisor targets of x squared. -/
theorem prime_global_targets (p : ℕ) (hp : p.Prime) (pr : p%4=1) :
    (∃ x y z, Sol p x y z) ↔
      ∃ s x d : ℕ, 2<s ∧ s<p ∧ 4*x=p+s ∧ d ∣ x^2 ∧ (s ∣ x+d ∨ s ∣ 1+4*d) := by
  have po := hp.two_le
  constructor
  · rintro ⟨x,y,z,sol⟩
    have ub := first_below_half p x y z hp (by omega) sol
    obtain ⟨hx,xy,yz,frac⟩ := sol
    have hy : 0<y := by omega
    have hz : 0<z := by omega
    have pp := hp.pos
    have lo : p<4*x := by
      by_contra! low
      have h := Nat.mul_le_mul_right (y*z) low
      have pos := Nat.mul_pos (Nat.mul_pos pp hx) hy
      field_simp at frac
      norm_cast at frac
      nlinarith
    let s := 4*x-p
    have eq : 4*x=p+s := by dsimp [s]; omega
    have hs : 2<s := by omega
    obtain ⟨d,h,c⟩ := (two_targets p x s hp hs (by omega) eq).1 ⟨y,z,hx,xy,yz,frac⟩
    exact ⟨s,x,d,hs,by omega,eq,h,c⟩
  · rintro ⟨s,x,d,hs,sp,eq,h,c⟩
    exact ⟨x,(two_targets p x s hp hs sp eq).2 ⟨d,h,c⟩⟩

#print axioms first_below_half
#print axioms prime_global_targets
end ErdosStrausOrdered
