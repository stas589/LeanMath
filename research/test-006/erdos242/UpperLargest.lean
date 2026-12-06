import PrimeRange
import Nonresidue

namespace ErdosStrausOrdered.UpperLargest

private theorem transfer (p t x d : ℕ) (pr : p%8=1) (sh : 4*x=p+t)
    (dp : 0<d) (dv : d ∣ x^2) : jacobiSym d t=jacobiSym d p := by
  induction d using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul q n hq ih =>
    rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_left,
      shift_character p t x q pr sh hq (hq.dvd_of_dvd_pow ((dvd_mul_right ..).trans dv)),
      ih (by by_contra! h; simp [show n=0 by omega] at dp) ((dvd_mul_left ..).trans dv)]

/-- The factor d=(4x-p)y-px is either divisible by p or is a nonresidue
of p for every strict solution. -/
theorem defect (p x y z : ℕ) (hp : p.Prime) (pr : p%8=1) (sol : Sol p x y z) :
    ∃ t d e : ℕ, 3≤t ∧ t<p ∧ 4*x=p+t ∧ 0<d ∧ d<e ∧ d*e=(p*x)^2 ∧
      t*y=p*x+d ∧ t*z=p*x+e ∧ (p ∣ d ∨ (d ∣ x^2 ∧ jacobiSym d p= -1)) := by
  have pp := hp.pos
  have two := hp.two_le
  have bound := first_below_half p x y z hp (by omega) sol
  obtain ⟨xp,xy,yz,fr⟩ := sol
  have yp : 0<y := by omega
  have zp : 0<z := by omega
  have eq : 4*x*y*z=p*(x*y+x*z+y*z) := by
    field_simp at fr
    norm_cast at fr
    nlinarith only [fr]
  have low : p<4*x := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right (y*z) h,eq,Nat.mul_pos (Nat.mul_pos pp xp) yp,
      Nat.zero_le (p*x*z)]
  let t := 4*x-p
  have sh : 4*x=p+t := by dsimp [t]; omega
  have sr : t%4=3 := by omega
  have tp : 0<t := by omega
  have lt : t<p := by omega
  have eq' : t*y*z=p*x*(y+z) := by nlinarith only [eq,congrArg (·*(y*z)) sh]
  have lower : p*x<t*y := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right z h,eq',Nat.mul_pos (Nat.mul_pos pp xp) yp]
  let d := t*y-p*x
  let e := t*z-p*x
  have dy : t*y=p*x+d := by dsimp [d]; omega
  have ez : t*z=p*x+e := by dsimp [e]; have := Nat.mul_lt_mul_of_pos_left yz tp; omega
  have prod : d*e=(p*x)^2 := by
    nlinarith only [congrArg (·*(t*z)) dy,congrArg (·*(p*x+d)) ez,
      congrArg (t*·) eq',congrArg ((p*x)*·) dy,congrArg ((p*x)*·) ez]
  have dp : 0<d := by omega
  refine ⟨t,d,e,by omega,lt,sh,dp,by have := Nat.mul_lt_mul_of_pos_left yz tp; omega,
    prod,dy,ez,?_⟩
  by_cases pd : p ∣ d
  · exact Or.inl pd
  have dv : d ∣ x^2 := by
    have dd : d ∣ p^2*x^2 := mul_pow p x 2 ▸ ⟨e,prod.symm⟩
    exact ((hp.coprime_iff_not_dvd.mpr pd).symm.pow_right 2).dvd_of_dvd_mul_left dd
  refine Or.inr ⟨dv,?_⟩
  rw [←transfer p t x d pr sh dp dv]
  have mod : (d:ℤ) ≡ -(2*(x:ℤ))^2 [ZMOD t] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((y:ℤ)+x),?_⟩
    have u : (4:ℤ)*x=p+t := by exact_mod_cast sh
    have v : (t:ℤ)*y=p*x+d := by exact_mod_cast dy
    nlinarith only [v,congrArg (·*(x:ℤ)) u]
  have ux : IsUnit (x:ZMod t) := by
    have up := (ZMod.isUnit_iff_coprime p t).2
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt tp lt))
    have r : (4:ZMod t)*x=p := by simpa using congrArg (Nat.cast : ℕ → ZMod t) sh
    exact isUnit_of_mul_isUnit_right (r ▸ up : IsUnit ((4:ZMod t)*x))
  have cp := (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega : t%2=1))).mul_left
    ((ZMod.isUnit_iff_coprime ..).1 ux)
  rw [jacobiSym.mod_left' mod,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_three_mod_four sr,jacobiSym.sq_one' (by exact_mod_cast cp : (2*(x:ℤ)).gcd t=1)]
  norm_num

/-- The ceiling improves with every certified initial interval of residues. -/
theorem ceiling (p x y z l : ℕ) (hp : p.Prime) (pr : p%8=1) (sol : Sol p x y z)
    (lp : l≤p) (small : ∀ a : ℕ, 0<a → a<l → jacobiSym a p=1) :
    48*l*z≤p*(p+3)*(p*(p+3)+4*l) := by
  obtain ⟨t,d,e,three,lt,sh,dp,_,prod,_,ez,dv⟩ := defect p x y z hp pr sol
  have dl : l≤d := by
    rcases dv with pd|⟨_,neg⟩
    · exact lp.trans (Nat.le_of_dvd dp pd)
    · by_contra! h
      rw [small d dp h] at neg
      contradiction
  have bound : l*t*z ≤ l*p*x+(p*x)^2 := by
    nlinarith only [congrArg (l*·) ez,prod,Nat.mul_le_mul_right e dl]
  apply (mul_le_mul_iff_right₀ (by omega : 0<t)).mp
  have big : 3*t≤p^2+4*l := by
    nlinarith only [Nat.mul_le_mul lt.le (show 3≤p by omega),Nat.zero_le (4*l)]
  obtain ⟨j,tj⟩ := Nat.exists_eq_add_of_le three
  have zpos := Nat.mul_le_mul_left (j*p^2) big
  calc
    _ ≤ 48*(l*p*x+(p*x)^2) := by nlinarith only [bound]
    _ = 12*l*p*(p+t)+3*p^2*(p+t)^2 := by rw [←sh]; ring
    _ ≤ _ := by rw [tj] at zpos ⊢; nlinarith only [zpos]

theorem hard_ceiling (p x y z : ℕ) (hp : p.Prime) (pr : p%24=1) (sol : Sol p x y z) :
    240*z≤p*(p+3)*(p*(p+3)+20) := by
  have pp := hp.two_le
  apply ceiling p x y z 5 hp (by omega) sol (by omega)
  intro a ap le
  have po := Nat.odd_iff.mpr (by omega : p%2=1)
  have cp : (2:ℤ).gcd p=1 := Nat.coprime_two_left.mpr po
  interval_cases a
  · simp
  · rw [show (↑(2:ℕ):ℤ)=2 by rfl,jacobiSym.at_two po,ZMod.χ₈_nat_mod_eight,show p%8=1 by omega]
    decide
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd (3:ℕ)) (by omega : p%4=1)]
    have r : (p:ℤ) ≡ 1 [ZMOD 3] := by exact_mod_cast (show p ≡ 1 [MOD 3] by change p%3=1; omega)
    rw [jacobiSym.mod_left' r,jacobiSym.one_left]
  · exact jacobiSym.sq_one' cp

theorem attain (n : ℕ) :
    let p := 120*n+97
    let x := 30*n+25
    let y := 1200*n^2+1970*n+810
    let z := p*(6*n+5)*y
    Sol p x y z ∧ 240*z=p*(p+3)*(p*(p+3)+20) := by
  dsimp only
  constructor
  · refine ⟨by positivity,by nlinarith [Nat.zero_le (n^2)],?_,?_⟩
    · exact lt_mul_of_one_lt_left (by positivity) (by nlinarith [Nat.zero_le (n^2)])
    · push_cast
      field_simp
      ring
  · ring

/-- The factor d for a solution with just z divisible by p has its own sharp
quadratic bound. It is the height in (4x-p)(4y-p)=p²+4d. -/
theorem inverse_height (p t x y d : ℕ) (pr : p%24=1) (tp : 0<t) (lt : t<p)
    (sh : 4*x=p+t) (dy : t*y=p*x+d)
    (dv : d ∣ x^2) (unit : d.Coprime t) : 80*d≤(p+7)^2 := by
  obtain ⟨m,hm⟩ := dv
  have tr : t%4=3 := by omega
  have xp : 0<x := by omega
  have mp : 0<m := by by_contra! h; simp [show m=0 by omega,xp.ne'] at hm
  have div : t ∣ 4*m+1 := by
    apply unit.symm.dvd_of_dvd_mul_left
    apply (ZMod.natCast_eq_zero_iff ..).1
    have a := congrArg (Nat.cast : ℕ → ZMod t) sh
    have b := congrArg (Nat.cast : ℕ → ZMod t) dy
    have c := congrArg (Nat.cast : ℕ → ZMod t) hm
    push_cast at *
    simp only [ZMod.natCast_self,add_zero,zero_mul] at a b
    linear_combination (x:ZMod t)*a - b - 4*c
  obtain ⟨u,hu⟩ := div
  have ur : u%4=3 := by
    have r := congrArg (·%4) hu
    simp [Nat.add_mod,Nat.mul_mod,tr] at r
    omega
  have xx : 16*(d*m)=(p+t)^2 := by rw [←hm,←sh]; ring
  by_cases small : t=3
  · have xodd : x%6=1 := by omega
    have min : 5≤m := by
      by_contra! w
      rw [small] at hu
      have m2 : m=2 := by omega
      have v := congrArg (·%2) hm
      simp [Nat.pow_mod,m2,show x%2=1 by omega] at v
    rw [small] at xx
    nlinarith only [xx,Nat.mul_le_mul_left d min,Nat.zero_le p]
  · have seven : 7≤t := by omega
    have min := Nat.mul_le_mul_left t (show 3≤u by omega)
    rw [←hu] at min
    have e : 3*t≤4*m+1 := by nlinarith only [min]
    let k := t-7
    have tk : t=k+7 := by dsimp [k]; omega
    have big : 20*t≤3*p^2+2*p+7 := by
      nlinarith only [Nat.mul_le_mul (show 7≤p by omega) (show t≤p by omega),Nat.zero_le p]
    have comp : 20*(p+t)^2+(p+7)^2≤3*t*(p+7)^2 := by
      have b := Nat.mul_le_mul_left k big
      rw [tk] at b ⊢
      nlinarith only [b]
    apply (mul_le_mul_iff_right₀ (show 0<3*t-1 by omega)).mp
    have id : 3*t-1+1=3*t := by omega
    nlinarith only [congrArg (·*((p+7)^2)) id,congrArg (·*(80*d)) id,
      Nat.mul_le_mul_left (80*d) e,xx,comp]

theorem height_attain (n : ℕ) :
    let p := 120*n+73
    let b := 6*n+4
    let x := 5*b
    let y := 5*b*(3*b-1)
    let z := 5*p*(3*b-1)
    Sol p x y z ∧ 7*y=p*x+5*b^2 ∧ 80*(5*b^2)=(p+7)^2 := by
  dsimp only
  rw [show 3*(6*n+4)-1=18*n+11 by omega]
  constructor
  · refine ⟨by positivity,?_,?_,?_⟩
    · exact lt_mul_of_one_lt_right (by positivity) (by omega)
    · apply (Nat.mul_lt_mul_right (by omega : 0<18*n+11)).2
      omega
    · push_cast
      field_simp
      ring
  · constructor <;> ring

#print axioms height_attain
#print axioms inverse_height
#print axioms hard_ceiling
#print axioms ceiling
#print axioms attain
#print axioms defect
end ErdosStrausOrdered.UpperLargest
