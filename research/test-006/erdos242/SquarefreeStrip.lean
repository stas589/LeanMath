import HalfGap
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt

namespace ErdosStrausOrdered.Ratios

private theorem parity_test (N D v t : ℕ) (nc : N%8=2)
    (diff : N=v+D^2) (prod : N=t*v) : t%4=3 ↔ D%4=2 := by
  have hh := congrArg (·%8) diff
  have gg := congrArg (·%8) prod
  rw [nc,Nat.add_mod,Nat.pow_mod] at hh
  rw [nc,Nat.mul_mod] at gg
  have dt := Nat.mod_lt D (by decide : 0<8)
  have vt := Nat.mod_lt v (by decide : 0<8)
  have tt := Nat.mod_lt t (by decide : 0<8)
  have tab : ∀ a b c : Fin 8, (b.val+a.val^2%8)%8=2 →
      (c.val*b.val)%8=2 → (c.val%4=3 ↔ a.val%4=2) := by decide
  have e := tab ⟨_,dt⟩ ⟨_,vt⟩ ⟨_,tt⟩ hh.symm gg.symm
  simpa [Nat.mod_mod_of_dvd _ (by decide : 4∣8)] using e

/-- If p+1 is squarefree, at most one first denominator in the endpoint
strip can work. All conditions on the candidate reduce to integer arithmetic. -/
theorem squarefree_strip (p x D : ℕ) (hp : p.Prime) (pr : p%24=1)
    (sf : Squarefree (p+1)) (xp : 0<x) (Dp : 0<D) (link : p+1=2*x+D)
    (inside : D^2<p+1) :
    (∃ y z, Sol p x y z) ↔
      D=(p+1).sqrt ∧ D%4=2 ∧ p+1-D^2 ∣ D := by
  rw [endpoint_strip p x D hp pr xp Dp link inside]
  let v := p+1-D^2
  have diff : p+1=v+D^2 := by dsimp [v]; omega
  have nc : (p+1)%8=2 := by omega
  constructor
  · rintro ⟨t,tr,eq⟩
    change t*v=p+1 at eq
    have dn : v ∣ p+1 := eq ▸ dvd_mul_left ..
    have dv : v ∣ D^2 := by
      have sub := Nat.dvd_sub dn (dvd_refl v)
      rwa [diff,Nat.add_sub_cancel_left] at sub
    have vd := ((Squarefree.squarefree_of_dvd dn sf).dvd_pow_iff_dvd (by decide : 2≠0)).1 dv
    have lim := Nat.le_of_dvd Dp vd
    refine ⟨le_antisymm (Nat.le_sqrt'.2 inside.le) (by
      have h := Nat.sqrt_lt'.2 (show p+1<(D+1)^2 by nlinarith only [diff,lim,D.zero_le])
      omega), (parity_test _ _ _ _ nc diff eq.symm).1 tr,vd⟩
  · rintro ⟨_,dr,vd⟩
    change v ∣ D at vd
    have dn : v ∣ p+1 := diff ▸ dvd_add (dvd_refl _) (vd.trans (dvd_pow_self _ (by decide : 2≠0)))
    obtain ⟨t,eq⟩ := dn
    have eq' : p+1=t*v := by rw [eq,mul_comm]
    exact ⟨t,(parity_test _ _ _ _ nc diff eq').2 dr,eq'.symm⟩

/-- The product constraint gives an elementary counting bound on inputs
supporting any solution in the endpoint strip, without a squarefree hypothesis. -/
theorem strip_parameters (p x y z D : ℕ) (hp : p.Prime) (pr : p%24=1)
    (sol : Sol p x y z) (Dp : 0<D) (link : p+1=2*x+D) (inside : D^2<p+1) :
    ∃ u j k : ℕ, 0<u ∧ 0<j ∧ 0<k ∧ j.Coprime k ∧ D=u*j*k ∧
      p+1=u*j^2*(u*k^2+1) ∧ (u*k^2+1)%4=3 := by
  obtain ⟨t,tr,top⟩ := (endpoint_strip _ _ _ hp pr sol.1 Dp link inside).1 ⟨y,z,sol⟩
  let v := p+1-D^2
  have vp : 0<v := by dsimp [v]; omega
  have diff : p+1=v+D^2 := by dsimp [v]; omega
  change t*v=p+1 at top
  have div : v ∣ D^2 := by
    have dd := Nat.dvd_sub (show v ∣ p+1 from top ▸ dvd_mul_left ..) (dvd_refl v)
    rwa [diff,Nat.add_sub_cancel_left] at dd
  let g := v.gcd D
  let j := v/g
  let k := D/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ vp
  have vj : g*j=v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v D)
  have Dk : g*k=D := Nat.mul_div_cancel' (Nat.gcd_dvd_right v D)
  have cop : j.Coprime k := Nat.coprime_div_gcd_div_gcd gp
  have jp : 0<j := by apply Nat.pos_of_ne_zero; intro h; rw [h,mul_zero] at vj; omega
  have kp : 0<k := by apply Nat.pos_of_ne_zero; intro h; rw [h,mul_zero] at Dk; omega
  have h : g*j ∣ g*(g*k^2) := by simpa only [vj,←Dk,pow_two,mul_assoc,mul_left_comm,mul_comm] using div
  have dv := Nat.dvd_of_mul_dvd_mul_left gp h
  obtain ⟨u,gu⟩ := (cop.pow_right 2).dvd_of_dvd_mul_right dv
  have up : 0<u := by apply Nat.pos_of_ne_zero; intro h; rw [h,mul_zero] at gu; omega
  have form : p+1=u*j^2*(u*k^2+1) := by rw [diff,←vj,←Dk,gu]; ring
  have vv : v=u*j^2 := by rw [←vj,gu]; ring
  have same : t=u*k^2+1 := by
    apply Nat.eq_of_mul_eq_mul_left vp
    calc
      v*t = p+1 := by rw [mul_comm,top]
      _ = v*(u*k^2+1) := by rw [vv,form]
  exact ⟨u,j,k,up,jp,kp,cop,by rw [←Dk,gu]; ring,form,same ▸ tr⟩

/-- Every hard prime with this factorization has a solution in the strip. -/
theorem of_strip_parameters (p u j k : ℕ) (hp : p.Prime) (pr : p%24=1)
    (up : 0<u) (jp : 0<j) (kp : 0<k)
    (form : p+1=u*j^2*(u*k^2+1)) (res : (u*k^2+1)%4=3) :
    ∃ x y z, Sol p x y z ∧ p+1=2*x+u*j*k ∧ (u*j*k)^2<p+1 := by
  let D := u*j*k
  let v := u*j^2
  have vp : 0<v := Nat.mul_pos up (pow_pos jp _)
  have dp : 0<D := Nat.mul_pos (Nat.mul_pos up jp) kp
  have diff : p+1=v+D^2 := by rw [form]; dsimp [v,D]; ring
  have inside : D^2<p+1 := by omega
  have even : Even u := by
    by_contra h
    have hu := Nat.not_even_iff_odd.mp h
    have hk : Odd k := by
      by_contra no
      have even := Nat.not_odd_iff_even.mp no
      obtain ⟨l,hl⟩ := even
      rw [hl] at res
      have e : u*(l+l)^2+1 = 4*(u*l^2)+1 := by ring
      rw [e] at res
      omega
    have e := hu.mul (hk.pow (n:=2))
    have mod := Nat.odd_iff.mp e
    omega
  have ed : Even D := (even.mul_right j).mul_right k
  have par := Nat.even_iff.mp ed
  have dl : D<p+1 := by nlinarith only [inside,Nat.le_mul_of_pos_right D dp]
  let x := (p+1-D)/2
  have link : p+1=2*x+D := by dsimp [x]; omega
  have xp : 0<x := by omega
  have vv : p+1-D^2=v := by omega
  obtain ⟨y,z,sol⟩ := (endpoint_strip _ _ _ hp pr xp dp link inside).2
    ⟨u*k^2+1,res,by rw [vv,form]; dsimp [v]; ring⟩
  exact ⟨x,y,z,sol,link,inside⟩

#print axioms of_strip_parameters
#print axioms strip_parameters
#print axioms squarefree_strip
end ErdosStrausOrdered.Ratios
