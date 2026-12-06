import ReducedRatios
import Mathlib.Tactic.NormNum.Prime

namespace ErdosStrausOrdered.Ratios

/-- Two denominators with reduced ratio a:b coprime to p satisfy a
uniform relative separation. -/
theorem separated_ratio (p a b : ℕ) (hp : p.Prime) (pr : p%4=1)
    (ha : 0<a) (ab : a<b) (cop : a.Coprime b) (away : ¬p ∣ a*b)
    (h : HasRatio p a b) : 8*(a*b) ≤ (3*p+1)*(b-a)^2 := by
  obtain ⟨t,dt,H⟩ := (ratio_classes _ _ _ hp (Nat.odd_iff.mpr (by omega)) ha ab.le cop away).1 h
  let d := b-a
  have bd : b=a+d := by dsimp [d]; omega
  have dp : 0<d := by dsimp [d]; omega
  change _ ≤ (3*p+1)*d^2
  obtain ⟨k,tk⟩ := dt
  have tp : 0<t := by by_contra! h; simp [show t=0 by omega] at tk; omega
  have tkbound : t≤a+b := Nat.le_of_dvd (by omega) ⟨k,tk⟩
  rcases H with ⟨m,hm⟩|⟨m,hm⟩
  · have mp : 0<m := by by_contra! h; simp [show m=0 by omega] at hm; omega
    have low := Nat.le_mul_of_pos_right (4*(a*b)) mp
    have sweet : 3*(a+b)≤4*(a*b)+1 := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1≤a by omega)
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 2≤b by omega)
      rw [hu,hv]; nlinarith
    have z := Nat.le_mul_of_pos_right (3*p+1) (pow_pos dp 2)
    nlinarith only [sweet,hm,low,tkbound,z]
  · have sr : t%4=3 := by
      have h := congrArg (·%4) hm
      simp only [Nat.add_mod,Nat.mul_mod,pr,Nat.mod_mod,one_mul] at h
      norm_num at h
      omega
    have aux : p*d^2+(a+b)*k+4*(a*b)*p=4*(a*b)*(m*((a+b)*k)) := by
      calc
        _ = p*(a+b)^2+(a+b)*k := by rw [bd]; ring
        _ = (1+p*t)*((a+b)*k) := by rw [tk]; ring
        _ = _ := by rw [hm]; ring
    have dd : 4*(a*b) ∣ p*d^2+(a+b)*k := by
      have sub := Nat.dvd_sub (dvd_mul_right (4*(a*b)) (m*((a+b)*k)))
        (dvd_mul_right (4*(a*b)) p)
      rwa [←aux,Nat.add_sub_cancel] at sub
    have bound := Nat.le_of_dvd (show 0<p*d^2+(a+b)*k by have := hp.pos; positivity) dd
    have ku : 3*((a+b)*k) ≤ (a+b)^2 := by
      have := Nat.mul_le_mul_right ((a+b)*k) (show 3≤t by omega)
      calc
        _ ≤ t*((a+b)*k) := this
        _ = _ := by rw [tk]; ring
    have z := Nat.mul_le_mul_left 3 bound
    rw [bd] at *
    nlinarith only [ku,z]

private theorem harmonic_bound (p x y z : ℕ) (hp : p.Prime) (pr : p%4=1) (po : 4<p)
    (sol : Sol p x y z) (yl : y<p) : p<x+y ∧ 12*(x*y)≤(3*p+1)*(x+y) ∧
      ∃ u : ℕ, u%4=3 ∧ (p*u+1)*(x+y)=4*u*(x*y) := by
  obtain ⟨xp,xy,yz,frac⟩ := sol
  have px := Nat.not_dvd_of_pos_of_lt xp (by omega : x<p)
  have py := Nat.not_dvd_of_pos_of_lt (show 0<y by omega) yl
  have yp : 0<y := by omega
  have zp : 0<z := by omega
  have pp := hp.pos
  have eq : 4*x*y*z=p*(x*y+x*z+y*z) := by
    field_simp at frac
    norm_cast at frac
    nlinarith only [frac]
  have dz : p ∣ z := by
    have d := hp.dvd_mul.mp (show p ∣ 4*x*y*z from eq ▸ dvd_mul_right ..)
    exact d.resolve_left (by intro h; rcases hp.dvd_mul.mp h with h|h
                             · exact (hp.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt (by decide) po) px
                             · exact py h)
  obtain ⟨k,hk⟩ := dz
  have kp : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  have ne : (4*k)*(x*y)=x*y+p*k*(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hk] at eq
    nlinarith only [eq]
  let t := 4*k-1
  have off : 4*k=t+1 := by dsimp [t]; omega
  have prod : t*(x*y)=p*(k*(x+y)) := by rw [off] at ne; nlinarith only [ne]
  have dt := (hp.dvd_mul.mp (show p ∣ t*(x*y) from prod ▸ dvd_mul_right ..)).resolve_right
    (fun h => (hp.dvd_mul.mp h).elim px py)
  obtain ⟨u,tu⟩ := dt
  have ur : u%4=3 := by
    have r := congrArg (·%4) tu
    rw [Nat.mul_mod,pr,one_mul,Nat.mod_mod] at r
    omega
  have tl : 3*p≤t := by rw [tu]; nlinarith only [Nat.mul_le_mul_left p (show 3≤u by omega)]
  have up := Nat.mul_le_mul_right (x*y) tl
  have u' : p*(3*(x*y)) ≤ p*(k*(x+y)) := by nlinarith only [prod,up]
  have v := Nat.le_of_mul_le_mul_left u' hp.pos
  have strict : p*(x+y)<4*(x*y) := by
    by_contra! h
    have u := Nat.mul_le_mul_right k h
    nlinarith only [u,ne,Nat.mul_pos xp yp]
  constructor
  · by_contra! small
    have u := Nat.mul_le_mul_right (x+y) small
    have sq := sq_nonneg ((x:ℤ)-y)
    zify at strict u
    nlinarith only [sq,u,strict]
  · refine ⟨?_,u,ur,?_⟩
    · apply Nat.le_of_mul_le_mul_left _ kp
      nlinarith only [v,ne]
    · have h : u*(x*y)=k*(x+y) := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [tu] at prod
        nlinarith only [prod]
      rw [←tu,←off]
      nlinarith only [h]

private theorem middle_small (p x y z d : ℕ) (hp : p.Prime) (po : 4<p)
    (sol : Sol p x y z) (low : 2*x<p) (pd : p=2*x+d) (large : ¬p≤5*d) : y<p := by
  have xp := sol.1
  have xy := sol.2.1
  have yz := sol.2.2.1
  have yp : 0<y := by omega
  have zp : 0<z := by omega
  by_contra! py
  have zz : 2*p≤z := by
    by_contra! upper
    have frac := sol.2.2.2
    field_simp at frac
    norm_cast at frac
    have eq : 4*x*y*z=p*(x*y+x*z+y*z) := by nlinarith only [frac]
    have h := hp.dvd_mul.mp (show p ∣ 4*x*y*z from eq ▸ dvd_mul_right ..)
    have elim (v : ℕ) (vl : p≤v) (vh : v<2*p) (div : p ∣ v) : v=p := by
      obtain ⟨k,rfl⟩ := div
      have := Nat.lt_of_mul_lt_mul_left (show p*k<p*2 by omega)
      interval_cases k <;> simp_all
    have px := Nat.not_dvd_of_pos_of_lt xp (by omega : x<p)
    have four := Nat.not_dvd_of_pos_of_lt (show 0<4 by decide) po
    have py' : p ∣ y := by
      rcases h with h|h
      · exact (hp.dvd_mul.mp h).resolve_left (fun h => (hp.dvd_mul.mp h).elim four px)
      · have := elim z (by omega) upper h; omega
    have ey := elim y py (by omega) py'
    subst y
    have h3 : 3*x*z=p*(x+z) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      nlinarith only [eq]
    have hdiv := hp.dvd_mul.mp (show p ∣ 3*x*z from h3 ▸ dvd_mul_right ..)
    rcases hdiv with h|h
    · exact (hp.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) px
    · have := elim z (by omega) upper h; omega
  have frac := sol.2.2.2
  have r : (1:ℚ)/y≤1/p := (one_div_le_one_div_of_le (by exact_mod_cast hp.pos) (by exact_mod_cast py))
  have t : (1:ℚ)/z≤1/(2*p) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast zz)
  have l : (4:ℚ)/p≤1/x+1/p+1/(2*p) := by linarith
  field_simp at l
  norm_cast at l
  omega

/-- Every solution at a hard prime stays a square-root distance from
the endpoint p/2, by the integrality of x+y and the cofactor of p in 4z/p-1. -/
theorem first_square_root_gap (p x y z : ℕ) (hp : p.Prime) (pr : p%4=1)
    (sol : Sol p x y z) : 2*(p+1)≤3*(p-2*x+1)^2 := by
  have pp := hp.two_le
  have po : 4<p := by omega
  have low := first_below_half p x y z hp (by omega) sol
  let d := p-2*x
  have pd : p=2*x+d := by dsimp [d]; omega
  change 2*(p+1) ≤ 3*(d+1)^2
  have dp : 0<d := by omega
  by_cases large : p≤5*d
  · obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (show 1≤d by omega)
    rw [rr] at large ⊢
    nlinarith only [large,Nat.zero_le (r^2),r.zero_le]
  have xp := sol.1
  have xy := sol.2.1
  have yz := sol.2.2.1
  have yp : 0<y := by omega
  have zp : 0<z := by omega
  have yl := middle_small p x y z d hp po sol low pd large
  obtain ⟨sum,upper,_⟩ := harmonic_bound p x y z hp pr po sol yl
  let v := x+y-(p+1)
  have vy : x+y=p+1+v := by dsimp [v]; omega
  have pos : 3*p+1≤12*x := by omega
  have add := Nat.mul_le_mul_right v pos
  zify at vy upper pd add
  nlinarith only [upper,add,congrArg (fun w : ℤ => w*(12*x)) vy,
    congrArg (fun w : ℤ => w*(3*p+1)) vy,congrArg (fun w : ℤ => w*(p+1-2*x+d+1)) pd,
    congrArg (fun w : ℤ => w*d) pd,congrArg (fun w : ℤ => w*x) pd,pd]

private theorem second_sum (p x y d : ℕ) (pd : p=2*x+d) (large : ¬ p≤5*d)
    (sum : p<x+y) (upper : 12*(x*y)≤(3*p+1)*(x+y)) (edge : x+y≠p+1) :
    5*(p+2)≤3*(d+2)^2 := by
  let v := x+y-(p+2)
  have vy : x+y=p+2+v := by dsimp [v]; omega
  have add := Nat.mul_le_mul_right v (show 3*p+1≤12*x by omega)
  zify at vy upper pd add ⊢
  nlinarith only [upper,add,congrArg (fun w : ℤ => w*(12*x)) vy,
    congrArg (fun w : ℤ => w*(3*p+1)) vy,congrArg (fun w : ℤ => w*(p+2-2*x+d+2)) pd,
    congrArg (fun w : ℤ => w*d) pd,congrArg (fun w : ℤ => w*x) pd,pd]

private theorem cofactor_23 (u p D : ℕ) (ur : u%4=3) (pr : p%24=1)
    (eq : u*D^2=(u-1)*(p+1)) : 23≤u := by
  by_contra! low
  obtain ⟨m,pm⟩ : ∃ m : ℕ, p=24*m+1 := ⟨p/24,by omega⟩
  have obs (q : ℕ) (dvd : q ∣ (u-1)*24)
      (bad : ∀ v : ZMod q, (u:ZMod q)*v^2 ≠ ((u-1:ℕ):ZMod q)*2) : False := by
    apply bad D
    have e := congrArg (Nat.cast : ℕ → ZMod q) eq
    rw [pm] at e
    have z := (ZMod.natCast_eq_zero_iff ..).2 dvd
    push_cast at e z
    linear_combination e + (m:ZMod q)*z
  interval_cases u <;> first | contradiction | exact obs 3 (by decide) (by decide) | exact obs 9 (by decide) (by decide) | exact obs 16 (by decide) (by decide)

/-- Optimal uniform shifted-square constant in the hard progression.
Equality is witnessed below by the prime 24793. -/
theorem hard_sharp_gap (p x y z : ℕ) (hp : p.Prime) (pr : p%24=1)
    (sol : Sol p x y z) : 22*(p+1) ≤ 23*(p-2*x+1)^2 := by
  have pp := hp.two_le
  have po : 4<p := by omega
  have p4 : p%4=1 := by omega
  have low := first_below_half p x y z hp (by omega) sol
  let d := p-2*x
  have pd : p=2*x+d := by dsimp [d]; omega
  change 22*(p+1)≤23*(d+1)^2
  have basic := first_square_root_gap p x y z hp p4 sol
  change 2*(p+1)≤3*(d+1)^2 at basic
  have dp : 3≤d := by by_contra! small; interval_cases d <;> omega
  obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le dp
  by_cases large : p≤5*d
  · rw [rr] at large ⊢
    nlinarith only [large,Nat.zero_le (r^2),r.zero_le]
  have yl := middle_small p x y z d hp po sol low pd large
  obtain ⟨sum,upper,u,ur,eq⟩ := harmonic_bound p x y z hp p4 po sol yl
  by_cases edge : x+y=p+1
  · have eq' : u*(d+1)^2=(u-1)*(p+1) := by
      have uu : u=(u-1)+1 := by omega
      rw [edge] at eq
      zify at pd edge eq uu ⊢
      linear_combination eq + 4*u*x*edge - (u*(d+1+p-2*x+1))*pd + (p+1)*uu
    have limit := cofactor_23 u p (d+1) ur pr eq'
    by_cases h : p+1≤(d+1)^2
    · nlinarith only [h,Nat.zero_le ((d+1)^2)]
    have z := Nat.mul_le_mul_right (p+1-(d+1)^2) limit
    have zz : p+1-(d+1)^2+(d+1)^2=p+1 := by omega
    have uu : u=(u-1)+1 := by omega
    zify at eq' z zz uu ⊢
    nlinarith only [eq',z,congrArg (fun w : ℤ => w*u) zz,
      congrArg (fun w : ℤ => w*23) zz,congrArg (fun w : ℤ => w*(p+1)) uu]
  · have bound := second_sum p x y d pd large sum upper edge
    rw [rr] at bound ⊢
    nlinarith only [bound,Nat.zero_le (r^2),r.zero_le]

theorem attained_sharp_gap :
    Nat.Prime 24793 ∧ 24793%24=1 ∧ Sol 24793 12320 12474 3534490080 ∧
      22*(24793+1)=23*(24793-2*12320+1)^2 := by
  exact ⟨by norm_num,by decide,⟨by decide,by decide,by decide,by norm_num⟩,by decide⟩

/-- The hard primes attaining the optimal uniform bound are exactly the
prime values 506*k^2-1 in the indicated progression. -/
theorem equality_family (p : ℕ) (hp : p.Prime) (pr : p%24=1) :
    (∃ x y z, Sol p x y z ∧ 22*(p+1)=23*(p-2*x+1)^2) ↔
      ∃ k : ℕ, 0<k ∧ p+1=506*k^2 := by
  constructor
  · rintro ⟨x,y,z,_,eq⟩
    let D := p-2*x+1
    change 22*(p+1)=23*D^2 at eq
    have div : 22 ∣ D^2 := (by decide : Nat.Coprime 22 23).dvd_of_dvd_mul_left
      (eq ▸ dvd_mul_right ..)
    have h2 := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 22).trans div)
    have h11 := (show Nat.Prime 11 by decide).dvd_of_dvd_pow ((by decide : 11 ∣ 22).trans div)
    have dd := (by decide : Nat.Coprime 2 11).mul_dvd_of_dvd_of_dvd h2 h11
    obtain ⟨k,dk⟩ := dd
    change D=22*k at dk
    have kk : 0<k := by by_contra! h; simp [show k=0 by omega,D] at dk
    refine ⟨k,kk,?_⟩
    rw [dk] at eq
    nlinarith only [eq]
  · rintro ⟨k,kp,fam⟩
    let a := 23*k-1
    let b := 23*k+1
    let x := 11*k*a
    let y := 11*k*b
    have aa : a+1=23*k := by dsimp [a]; omega
    have bb : b=23*k+1 := rfl
    have ap : 0<a := by omega
    have ab : a<b := by omega
    have xp : 0<x := Nat.mul_pos (Nat.mul_pos (by decide) kp) ap
    have xy : x<y := Nat.mul_lt_mul_of_pos_left ab (by positivity)
    have ysmall : y<p := by
      dsimp [y,b]
      obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (show 1≤k by omega)
      rw [rr] at fam ⊢
      nlinarith only [fam,r.zero_le,Nat.zero_le (r^2)]
    obtain ⟨l,hl⟩ : 4 ∣ 23*p+1 := by exact Nat.dvd_of_mod_eq_zero (by omega)
    have lp : 0<l := by omega
    have yp := xp.trans xy
    have pp := hp.pos
    have zp := Nat.mul_pos pp lp
    have yz : y<p*l := ysmall.trans_le (Nat.le_mul_of_pos_right _ lp)
    have sum : x+y=p+1 := by
      dsimp [x,y]
      rw [bb]
      nlinarith only [fam,congrArg (fun w : ℕ => w*(11*k)) aa]
    have pq : (p:ℚ)=506*k^2-1 := by
      have e : (p:ℚ)+1=506*k^2 := by exact_mod_cast fam
      linarith
    have X : (x:ℚ)=11*k*(23*k-1) := by
      have A : (a:ℚ)+1=23*k := by exact_mod_cast aa
      dsimp [x]; push_cast; linear_combination 11*(k:ℚ)*A
    have Y : (y:ℚ)=11*k*(23*k+1) := by simp [y,b]
    have L : (l:ℚ)=(23*p+1)/4 := by
      have eq : 23*(p:ℚ)+1=4*l := by exact_mod_cast hl
      linarith
    have frac : (4/p:ℚ)=1/x+1/y+1/(p*l:ℕ) := by
      push_cast
      field_simp
      rw [X,Y,L,pq]
      ring
    refine ⟨x,y,p*l,⟨xp,xy,yz,frac⟩,?_⟩
    have diff : p-2*x+1=22*k := by
      have extra : y=x+22*k := by
        dsimp [x,y]
        have e : b=a+2 := by omega
        rw [e]; ring
      omega
    rw [diff,fam]; ring

/-- Complete first-denominator test inside the top square-root strip.
Here D=p+1-2x is positive, and D^2<p+1. -/
theorem endpoint_strip (p x D : ℕ) (hp : p.Prime) (pr : p%24=1)
    (xp : 0<x) (Dp : 0<D) (link : p+1=2*x+D) (inside : D^2<p+1) :
    (∃ y z, Sol p x y z) ↔
      ∃ t : ℕ, t%4=3 ∧ t*((p+1)-D^2)=p+1 := by
  have pp := hp.two_le
  have po : 4<p := by omega
  have p4 : p%4=1 := by omega
  have xp' : x<p := by omega
  constructor
  · rintro ⟨y,z,sol⟩
    let d := p-2*x
    have low := first_below_half p x y z hp (by omega) sol
    have pd : p=2*x+d := by dsimp [d]; omega
    have de : D=d+1 := by omega
    have basic := first_square_root_gap p x y z hp p4 sol
    change 2*(p+1)≤3*(d+1)^2 at basic
    have dp : 3≤d := by by_contra! h; interval_cases d <;> omega
    obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le dp
    have large : ¬ p≤5*d := by
      rw [de,rr] at inside
      rw [rr]
      nlinarith only [inside,r.zero_le,Nat.zero_le (r^2)]
    have yl := middle_small p x y z d hp po sol low pd large
    obtain ⟨sum,upper,t,tr,eq⟩ := harmonic_bound p x y z hp p4 po sol yl
    have edge : x+y=p+1 := by
      by_contra fail
      have lim := second_sum p x y d pd large sum upper fail
      rw [rr] at lim
      rw [de,rr] at inside
      nlinarith only [lim,inside,Nat.zero_le (r^2),r.zero_le]
    refine ⟨t,tr,?_⟩
    have diff : p+1-D^2+D^2=p+1 := by omega
    rw [edge] at eq
    zify at eq link edge diff ⊢
    linear_combination t*diff - eq - 4*t*x*edge + t*(D+p+1-2*x)*link
  · rintro ⟨t,tr,top⟩
    let y := p+1-x
    have sum : x+y=p+1 := by dsimp [y]; omega
    have xy : x<y := by omega
    have yp : 0<y := by omega
    have ys : y≤p := by omega
    obtain ⟨l,hl⟩ : 4 ∣ p*t+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,Nat.mul_mod,p4,tr]
    have lp : 1<l := by
      have u := Nat.mul_le_mul_left p (show 3≤t by omega)
      omega
    have ppos := hp.pos
    have yz : y<p*l := ys.trans_lt (by nlinarith only [Nat.mul_lt_mul_of_pos_left lp ppos])
    have diff : p+1-D^2+D^2=p+1 := by omega
    have E : (p*t+1)*(x+y)=4*t*(x*y) := by
      zify at top diff sum link ⊢
      linear_combination t*diff - top - 4*t*x*sum +
        (p*t+1)*sum + t*(D+p+1-2*x)*link
    have identity : t*(x*y)=l*(x+y) := by
      rw [hl] at E
      nlinarith only [E]
    refine ⟨y,p*l,xp,xy,yz,?_⟩
    push_cast
    field_simp
    norm_cast
    nlinarith only [congrArg (fun w : ℕ => w*(x*y)) hl,
      congrArg (fun w : ℕ => w*p) identity]

#print axioms endpoint_strip
#print axioms equality_family
#print axioms hard_sharp_gap
#print axioms attained_sharp_gap
#print axioms first_square_root_gap
#print axioms separated_ratio
end ErdosStrausOrdered.Ratios
