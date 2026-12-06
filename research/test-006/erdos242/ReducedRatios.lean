import PrimeRange
import Nonresidue

namespace ErdosStrausOrdered.Ratios

private theorem unit_data (p x s : ℕ) (hp : p.Prime) (hs : 0<s) (sn : s<p)
    (shift : 4*x=p+s) : (p*x).Coprime s := by
  have up : IsUnit (p:ZMod s) := (ZMod.isUnit_iff_coprime ..).2
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs sn))
  have px : (4:ZMod s)*x=p := by simpa using congrArg (Nat.cast : ℕ → ZMod s) shift
  have ux := isUnit_of_mul_isUnit_right (px ▸ up : IsUnit ((4:ZMod s)*x))
  exact (ZMod.isUnit_iff_coprime ..).1 (by simpa using up.mul ux)

private theorem eqn (p x s g a b : ℕ) (hp : 0<p) (hx : 0<x) (hg : 0<g)
    (ha : 0<a) (hb : 0<b) (shift : 4*x=p+s) :
    ((4/p:ℚ)=1/x+1/(g*a:ℕ)+1/(g*b:ℕ)) ↔ s*(a*b)*g=(p*x)*(a+b) := by
  have sh : (4:ℚ)*x=p+s := by exact_mod_cast shift
  push_cast
  field_simp
  constructor
  · intro h
    exact_mod_cast (show (s:ℚ)*(a*b)*g=p*x*(a+b) by
      linear_combination h - (a*b*g)*sh)
  · intro h
    have t : (s:ℚ)*(a*b)*g=p*x*(a+b) := by exact_mod_cast h
    linear_combination t + (a*b*g)*sh

/-- All reduced ratios of the last two denominators at a prescribed shift. -/
theorem reduced_ratio (p x s a b : ℕ) (hp : p.Prime) (hs : 0<s) (sn : s<p)
    (shift : 4*x=p+s) (ha : 0<a) (ab : a<b) (cop : a.Coprime b) :
    (∃ g, Sol p x (g*a) (g*b)) ↔ a*b ∣ p*x ∧ s ∣ a+b := by
  have hx : 0<x := by omega
  have hb : 0<b := by omega
  have cp := unit_data p x s hp hs sn shift
  have cr : (a*b).Coprime (a+b) :=
    (Nat.coprime_self_add_right.mpr cop).mul_left (Nat.coprime_add_self_right.mpr cop.symm)
  constructor
  · rintro ⟨g,_,xy,_,frac⟩
    have hg : 0<g := by by_contra! h; simp [show g=0 by omega] at xy
    have h := (eqn p x s g a b hp.pos hx hg ha hb shift).1 frac
    exact ⟨cr.dvd_of_dvd_mul_right (h ▸ ⟨s*g,by ring⟩),
      cp.symm.dvd_of_dvd_mul_left (h ▸ ⟨a*b*g,by ring⟩)⟩
  · rintro ⟨⟨k,hk⟩,⟨t,ht⟩⟩
    have kp : 0<k := by by_contra! h; simp [show k=0 by omega,hp.ne_zero,hx.ne'] at hk
    have tp : 0<t := by by_contra! h; simp [show t=0 by omega] at ht; omega
    let g := k*t
    have gp : 0<g := Nat.mul_pos kp tp
    have h : s*(a*b)*g=p*x*(a+b) := by rw [hk,ht]; dsimp [g]; ring
    have low : x<g*a := by
      by_contra! small
      have u := Nat.mul_le_mul_right (s*b) small
      have w := Nat.mul_lt_mul_of_pos_right sn (Nat.mul_pos hx hb)
      nlinarith only [h,u,w,Nat.zero_le (p*x*a)]
    exact ⟨g,hx,low,Nat.mul_lt_mul_of_pos_left ab gp,(eqn _ _ _ _ _ _ hp.pos hx gp ha hb shift).2 h⟩

private theorem transfer (p x s d : ℕ) (pr : p%8=1) (shift : 4*x=p+s)
    (hd : d ∣ x) (dp : 0<d) : jacobiSym d s=jacobiSym d p := by
  induction d using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul q d prime ih =>
    rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_left,
      shift_character p s x q pr shift prime ((dvd_mul_right ..).trans hd),
      ih ((dvd_mul_left ..).trans hd) (by by_contra! h; simp [show d=0 by omega] at dp)]

private theorem opposite_character (s a b : ℕ) (sr : s%4=3) (cop : a.Coprime b)
    (div : s ∣ a+b) : jacobiSym (a*b:ℕ) s = -1 := by
  have cb := (Nat.coprime_add_self_right.mpr cop.symm).coprime_dvd_right div
  have sq := jacobiSym.sq_one (a:=(b:ℤ)) (b:=s) (by simpa [Nat.Coprime] using cb)
  obtain ⟨k,hk⟩ := div
  have mod : (a:ℤ) ≡ -(b:ℤ) [ZMOD s] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(k:ℤ),?_⟩
    have h : (a:ℤ)+b=s*k := by exact_mod_cast hk
    linarith
  rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mod_left' mod,
    jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four sr]
  nlinarith

/-- When p does not divide the reduced ratio, its numerator times its
denominator is a quadratic nonresidue of p. -/
theorem ratio_nonresidue (p x s a b g : ℕ) (hp : p.Prime) (pr : p%8=1)
    (sn : s<p) (shift : 4*x=p+s) (ha : 0<a) (ab : a<b) (cop : a.Coprime b)
    (sol : Sol p x (g*a) (g*b)) (away : ¬ p ∣ a*b) : jacobiSym (a*b:ℕ) p = -1 := by
  have sr : s%4=3 := by omega
  obtain ⟨d,sum⟩ := (reduced_ratio _ _ _ _ _ hp (by omega) sn shift ha ab cop).1 ⟨g,sol⟩
  have dvd := (hp.coprime_iff_not_dvd.mpr away).symm.dvd_of_dvd_mul_left d
  rw [←transfer p x s _ pr shift dvd (Nat.mul_pos ha (by omega))]
  exact opposite_character _ _ _ sr cop sum

/-- The selected pair may occupy any two positions in the decomposition. -/
def HasRatio (p a b : ℕ) : Prop :=
  ∃ w g : ℕ, 0<w ∧ 0<g ∧ (4/p:ℚ)=1/w+1/(g*a:ℕ)+1/(g*b:ℕ)

/-- For a fixed reduced ratio coprime to p, the only possible classes of
p modulo 4ab are minus a divisor of a+b, or its negative inverse. -/
theorem ratio_classes (p a b : ℕ) (hp : p.Prime) (po : Odd p) (ha : 0<a)
    (ab : a≤b) (cop : a.Coprime b) (away : ¬ p ∣ a*b) :
    HasRatio p a b ↔ ∃ t : ℕ, t ∣ a+b ∧ (4*(a*b) ∣ p+t ∨ 4*(a*b) ∣ 1+p*t) := by
  have hb : 0<b := by omega
  have cpos : 0<a+b := by omega
  have cp := hp.coprime_iff_not_dvd.mpr away
  have small : a+b+1<4*(a*b) := by nlinarith [Nat.mul_le_mul_right b (show 1≤a by omega)]
  have p4 : p.Coprime 4 := by exact (Nat.coprime_two_right.mpr po).pow_right 2
  constructor
  · rintro ⟨w,g,wp,gp,frac⟩
    have low : p<4*w := by
      have u : (0:ℚ)<1/(g*a:ℕ)+1/(g*b:ℕ) := by positivity
      have lt : (1:ℚ)/w<4/p := by linarith
      have := (div_lt_div_iff₀ (by exact_mod_cast wp) (by exact_mod_cast hp.pos)).1 lt
      exact_mod_cast (by simpa using this : (p:ℚ)<4*w)
    let s := 4*w-p
    have sh : 4*w=p+s := by dsimp [s]; omega
    have eq := (eqn p w s g a b hp.pos wp gp ha hb sh).1 frac
    have cr : (a*b).Coprime (a+b) :=
      (Nat.coprime_self_add_right.mpr cop).mul_left (Nat.coprime_add_self_right.mpr cop.symm)
    have wd : a*b ∣ w := cp.symm.dvd_of_dvd_mul_left
      (cr.dvd_of_dvd_mul_right (eq ▸ ⟨s*g,by ring⟩))
    obtain ⟨m,wm⟩ := wd
    have full : 4*(a*b) ∣ p+s := ⟨m,by rw [←sh,wm]; ring⟩
    have sd : s ∣ p^2*(a+b) := by
      apply (ZMod.natCast_eq_zero_iff ..).1
      have mod := congrArg (Nat.cast : ℕ → ZMod s) eq
      have v := congrArg (Nat.cast : ℕ → ZMod s) sh
      push_cast at *
      simp only [ZMod.natCast_self,zero_mul,add_zero] at mod v
      linear_combination -(4:ZMod s)*mod - (p:ZMod s)*(a+b)*v
    obtain ⟨u,t,hu,ht,spl⟩ := exists_dvd_and_dvd_of_dvd_mul sd
    obtain ⟨i,hi,ui⟩ := (Nat.dvd_prime_pow hp).1 hu
    rw [spl,ui] at full
    refine ⟨t,ht,?_⟩
    interval_cases i
    · exact Or.inl (by simpa using full)
    · have h : 4*(a*b) ∣ p*(1+t) := by convert full using 1; ring
      have bad := (p4.mul_right cp).symm.dvd_of_dvd_mul_left h
      have ub := Nat.le_of_dvd cpos ht
      exact False.elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) bad)
    · have h : 4*(a*b) ∣ p*(1+p*t) := by convert full using 1; ring
      exact Or.inr ((p4.mul_right cp).symm.dvd_of_dvd_mul_left h)
  · rintro ⟨t,⟨k,tk⟩,h⟩
    have tp : 0<t := by by_contra! h; simp [show t=0 by omega] at tk; omega
    have kp : 0<k := by by_contra! h; simp [show k=0 by omega] at tk; omega
    rcases h with ⟨m,hm⟩|⟨m,hm⟩
    · have mp : 0<m := by by_contra! h; simp [show m=0 by omega] at hm; omega
      have sh : 4*(a*b*m)=p+t := by rw [hm]; ring
      refine ⟨a*b*m,p*k*m,by positivity,by have := hp.pos; positivity,?_⟩
      apply (eqn _ _ _ _ _ _ hp.pos (by positivity) (by have := hp.pos; positivity) ha hb sh).2
      rw [tk]; ring
    · have mp : 0<m := by by_contra! h; simp [show m=0 by omega] at hm
      have sh : 4*(p*(a*b*m))=p+p^2*t := by
        calc
          _ = p*(4*(a*b)*m) := by ring
          _ = p+p^2*t := by rw [←hm]; ring
      refine ⟨p*(a*b*m),k*m,by have := hp.pos; positivity,by positivity,?_⟩
      apply (eqn _ _ _ _ _ _ hp.pos (by have := hp.pos; positivity) (by positivity) ha hb sh).2
      rw [tk]; ring

/-- The nonresidue constraint applies to *any* pair of denominators,
including the two smallest and pairs involving the first denominator. -/
theorem arbitrary_pair_character (p a b : ℕ) (hp : p.Prime) (pr : p%8=1)
    (ha : 0<a) (ab : a<b) (cop : a.Coprime b) (away : ¬ p ∣ a*b)
    (h : HasRatio p a b) : jacobiSym (a*b:ℕ) p = -1 := by
  obtain ⟨t,ht,hm⟩ := (ratio_classes _ _ _ hp (Nat.odd_iff.mpr (by omega)) ha ab.le cop away).1 h
  have pos := Nat.mul_pos ha (show 0<b by omega)
  rcases hm with ⟨m,hm⟩|⟨m,hm⟩
  · have sh : 4*(a*b*m)=p+t := by rw [hm]; ring
    have tr := transfer p _ t _ pr sh (dvd_mul_right (a*b) m) pos
    rw [←tr]
    exact opposite_character _ _ _ (by omega) cop ht
  · have sh : 4*(a*b*(p*m))=p+p^2*t := by
      calc
        _ = p*(4*(a*b)*m) := by ring
        _ = p+p^2*t := by rw [←hm]; ring
    have tr := transfer p _ _ _ pr sh (dvd_mul_right (a*b) (p*m)) pos
    have cp := (hp.coprime_iff_not_dvd.mpr away).symm
    have one := jacobiSym.sq_one (a:=((a*b:ℕ):ℤ)) (b:=p) (by change (a*b).gcd p=1; exact cp)
    have pt : p^2%4=1 := by rw [pow_two,Nat.mul_mod,show p%4=1 by omega]
    have sr : t%4=3 := by
      have hh := congrArg (·%4) sh
      simp only [Nat.mul_mod_right,Nat.add_mod,Nat.mul_mod,pt,one_mul,Nat.mod_mod,
        show p%4=1 by omega] at hh
      omega
    have : NeZero t := ⟨by omega⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [jacobiSym.mul_right,jacobiSym.pow_right,one,one_mul,
      opposite_character _ _ _ sr cop ht] at tr
    exact tr.symm

#print axioms arbitrary_pair_character
#print axioms ratio_classes
#print axioms reduced_ratio
#print axioms ratio_nonresidue
end ErdosStrausOrdered.Ratios
