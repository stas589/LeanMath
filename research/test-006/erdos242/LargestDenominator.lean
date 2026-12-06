import PrimeRange

namespace ErdosStrausOrdered.Largest

private theorem single (p x v D : ℕ) (hp : p.Prime) (pr : p%4=1)
    (xp : 0<x) (xp' : x<p) (_vp : 0<v) (dp : 0<D)
    (free : ¬p ∣ v) (eq : 4*x*v*D=x*v+p*D*(x+v)) :
    3*p+1≤4*D ∧ v<p*D := by
  let k := 4*D-1
  have K : k+1=4*D := by dsimp [k]; omega
  have e : k*(x*v)=p*(D*(x+v)) := by nlinarith only [eq,congrArg (·*(x*v)) K]
  have dvd := hp.dvd_mul.mp (show p ∣ k*(x*v) from e ▸ dvd_mul_right ..)
  obtain ⟨t,kt⟩ := dvd.resolve_right (fun h => (hp.dvd_mul.mp h).elim
    (Nat.not_dvd_of_pos_of_lt xp xp') free)
  have rem := congrArg (·%4) K
  rw [kt,Nat.add_mod,Nat.mul_mod,pr] at rem
  simp at rem
  have min : 3≤t := by omega
  have red : t*(x*v)=D*(x+v) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [kt] at e
    nlinarith only [e]
  have lt : D<t*x := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_right v h,red,Nat.mul_pos dp xp]
  constructor
  · have := Nat.mul_le_mul_left p min
    omega
  · have u := Nat.mul_le_mul_right v (show D+1≤t*x by omega)
    have w := Nat.mul_lt_mul_of_pos_left xp' dp
    nlinarith only [u,red,w]

/-- Every solution below the single-multiple threshold gives an exact
factorization (4A−1)(4B−1)=4ph+1 with h dividing AB. -/
theorem split_largest (p x y z : ℕ) (hp : p.Prime) (pr : p%4=1)
    (sol : Sol p x y z) :
    ∃ B, 0<B ∧ z=p*B ∧ ((¬p ∣ y ∧ 3*p+1≤4*B) ∨
      ∃ A h : ℕ, 0<A ∧ A<B ∧ 0<h ∧ y=p*A ∧ p*h+A+B=4*A*B ∧ x*h=A*B) := by
  have pp := hp.pos
  have po := hp.two_le
  have bound := first_below_half p x y z hp (by omega) sol
  obtain ⟨xp,xy,yz,fr⟩ := sol
  have yp : 0<y := by omega
  have zp : 0<z := by omega
  have eq : 4*x*y*z=p*(x*y+x*z+y*z) := by
    field_simp at fr
    norm_cast at fr
    nlinarith only [fr]
  have px := Nat.not_dvd_of_pos_of_lt xp (by omega : x<p)
  have four : ¬p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have dyz : p ∣ y ∨ p ∣ z := by
    have d := hp.dvd_mul.mp (show p ∣ 4*x*y*z from eq ▸ dvd_mul_right ..)
    exact d.imp_left (fun h => (hp.dvd_mul.mp h).resolve_left (fun h => (hp.dvd_mul.mp h).elim four px))
  have red (w v D : ℕ) (wv : y*z=w*v) (sum : y+z=w+v) (wd : w=p*D) :
      4*x*v*D=x*v+p*D*(x+v) := by
    apply Nat.eq_of_mul_eq_mul_left pp
    rw [wd] at wv sum
    nlinarith only [eq,congrArg (4*x*·) wv,congrArg (p*x*·) sum,congrArg (p*·) wv]
  have dz : p ∣ z := by
    by_contra free
    obtain ⟨D,Dy⟩ := dyz.resolve_right free
    have Dp : 0<D := by by_contra! h; simp [show D=0 by omega] at Dy; omega
    have res := single p x z D hp pr xp (by omega) zp Dp free (red y z D rfl rfl Dy)
    omega
  obtain ⟨B,hB⟩ := dz
  have Bp : 0<B := by by_contra! h; simp [show B=0 by omega] at hB; omega
  have E := red z y B (mul_comm ..) (add_comm ..) hB
  refine ⟨B,Bp,hB,?_⟩
  by_cases dy : p ∣ y
  · right
    obtain ⟨A,hA⟩ := dy
    have Ap : 0<A := by by_contra! h; simp [show A=0 by omega] at hA; omega
    have AB := (Nat.mul_lt_mul_left pp).mp (hA ▸ hB ▸ yz : p*A<p*B)
    have e : 4*x*A*B=x*(A+B)+p*(A*B) := by
      apply Nat.eq_of_mul_eq_mul_left pp
      rw [hA] at E
      nlinarith only [E]
    have lt : A+B<4*A*B := by nlinarith [Nat.mul_le_mul_right B (show 1≤A by omega)]
    let c := 4*A*B-(A+B)
    have hc : c+(A+B)=4*A*B := by dsimp [c]; omega
    have e' : x*c=p*(A*B) := by nlinarith only [congrArg (x*·) hc,e]
    obtain ⟨h,ch⟩ := (hp.dvd_mul.mp (show p ∣ x*c from e' ▸ dvd_mul_right ..)).resolve_left px
    refine ⟨A,h,Ap,AB,?_,hA,by omega,?_⟩
    · by_contra! u
      rw [show h=0 by omega,mul_zero] at ch
      omega
    · apply Nat.eq_of_mul_eq_mul_left pp
      rw [ch] at e'
      nlinarith only [e']
  · exact Or.inl ⟨dy,(single p x y B hp pr xp (by omega) yp Bp dy E).1⟩

private theorem model (p A B : ℕ) (ap : 0<A) (ab : A<B) (eq : p+A+B=4*A*B) :
    Sol p (A*B) (p*A) (p*B) := by
  have bp : 0<B := by omega
  have pb : B<p := by nlinarith [Nat.mul_le_mul_right B (show 1≤A by omega)]
  have pp : 0<p := by omega
  refine ⟨by positivity,by simpa [mul_comm] using Nat.mul_lt_mul_right ap |>.mpr pb,
    Nat.mul_lt_mul_of_pos_left ab pp,?_⟩
  push_cast
  field_simp
  norm_cast
  nlinarith only [eq]

/-- Sharp lower envelope for the largest denominator, including the
classification of every equality triple. -/
theorem sharp_largest (p x y z : ℕ) (hp : p.Prime) (pr : p%4=1) (sol : Sol p x y z) :
    ∃ B, z=p*B ∧ p+6*B≤4*B^2+1 ∧
      (p+6*B=4*B^2+1 → x=(B-1)*B ∧ y=p*(B-1)) := by
  obtain ⟨B,Bp,bz,one|two⟩ := split_largest p x y z hp pr sol
  · have pp := hp.two_le
    obtain ⟨_,bound⟩ := one
    have big : 3≤B := by omega
    have strict : p+6*B<4*B^2+1 := by nlinarith [Nat.mul_le_mul_right B big]
    exact ⟨B,bz,strict.le,by omega⟩
  · obtain ⟨A,h,ap,ab,hp',ay,e,ex⟩ := two
    obtain ⟨c,bc⟩ := Nat.exists_eq_add_of_le (show A+1≤B by omega)
    have gap : 4*B^2+1+p+ c=p+6*B+p*h+4*B*c := by
      nlinarith only [e,congrArg (4*B*·) bc,bc]
    have w := Nat.mul_le_mul_right p (show 1≤h by omega)
    have u := Nat.mul_le_mul_right c (show 1≤B by omega)
    refine ⟨B,bz,by nlinarith only [gap,w,u,Nat.zero_le (B*c)],?_⟩
    intro tight
    have zero : c=0 := by nlinarith only [gap,w,u,tight,Nat.zero_le c]
    have ph : p*h=p := by simp [zero,tight] at gap; omega
    have he : h=1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using ph)
    have ae : B-1=A := by omega
    simpa [ae,he] using And.intro ex ay

theorem attain (p B : ℕ) (bb : 2≤B) (eq : p+6*B=4*B^2+1) :
    Sol p ((B-1)*B) (p*(B-1)) (p*B) := by
  apply model p (B-1) B (by omega) (by omega)
  nlinarith only [eq,congrArg (4*B*·) (show B-1+1=B by omega),show B-1+1=B by omega]

/-- Exact factor-pair search throughout the entire first band. -/
theorem first_band (p : ℕ) (hp : p.Prime) (pr : p%4=1) :
    (∃ x y z, Sol p x y z ∧ 2*z^2≤p^3) ↔
      ∃ A B : ℕ, 0<A ∧ A<B ∧ p+A+B=4*A*B ∧ 2*B^2≤p := by
  constructor
  · rintro ⟨x,y,z,sol,band⟩
    obtain ⟨B,Bp,rfl,br⟩ := split_largest p x y z hp pr sol
    have ub : 2*B^2≤p := by
      apply (mul_le_mul_iff_right₀ (pow_pos hp.pos 2)).mp
      nlinarith only [band]
    rcases br with ⟨_,bad⟩|⟨A,h,ap,ab,hpos,_,eq,_⟩
    · nlinarith [Nat.mul_le_mul_right B (show 1≤B by omega)]
    · have hsmall : h<2 := by
        by_contra! hbig
        nlinarith only [Nat.mul_le_mul_left p hbig,Nat.mul_le_mul_right B ab.le,ub,eq,ap,Nat.zero_le B]
      exact ⟨A,B,ap,ab,by simpa [show h=1 by omega] using eq,ub⟩
  · rintro ⟨A,B,ap,ab,e,ub⟩
    refine ⟨_,_,_,model p A B ap ab e,?_⟩
    nlinarith only [Nat.mul_le_mul_left (p^2) ub]

#print axioms first_band
#print axioms sharp_largest
#print axioms attain
#print axioms split_largest
end ErdosStrausOrdered.Largest
