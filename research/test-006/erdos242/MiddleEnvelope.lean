import ReducedRatios

namespace ErdosStrausOrdered.MiddleEnvelope

/-- Arithmetic restrictions at the lowest shift when both reduced terms divide x. -/
theorem row_residues (D a b : ℕ) (prod : (D*a*b)%6=1) (sum : (a+b)%3=0) :
    D%6=5 ∧ a%2=1 ∧ b%2=1 := by
  have prod' : (D%6*(a%6)*(b%6))%6=1 := by simpa [Nat.mul_mod] using prod
  have sum' : ((a%6)%3+(b%6)%3)%3=0 := by omega
  have table : ∀ i j k : Fin 6, (i.val*j.val*k.val)%6=1 →
      (j.val%3+k.val%3)%3=0 → i.val=5 ∧ j.val%2=1 ∧ k.val%2=1 := by decide
  obtain ⟨hi,hj,hk⟩ := table ⟨D%6,Nat.mod_lt _ (by decide)⟩
    ⟨a%6,Nat.mod_lt _ (by decide)⟩ ⟨b%6,Nat.mod_lt _ (by decide)⟩ prod' sum'
  exact ⟨hi,by dsimp at hj; omega,by dsimp at hk; omega⟩

/-- For U=D*a*h the squared inequality has an exact nonnegative remainder. -/
theorem remainder (p D a h U : ℕ) (scale : 4*D*a*(a+h)=p+3)
    (deficit : U=D*a*h) :
    4*(U^2+20*U)+20*(4*D*a^2)=20*(p+3)+D*h^2*(4*D*a^2) := by
  rw [←scale,deficit]
  ring

theorem sharp_bound (p D a h U : ℕ) (ap : 0<a) (dp : 5≤D) (gap : 2≤h)
    (scale : 4*D*a*(a+h)=p+3) (deficit : U=D*a*h) :
    5*(p+3)≤U^2+20*U ∧ (U^2+20*U=5*(p+3) ↔ D=5 ∧ h=2) := by
  have rem := remainder p D a h U scale deficit
  have hh : 4≤h^2 := by nlinarith [sq_nonneg ((h:ℤ)-2)]
  have wt : 20≤D*h^2 := Nat.mul_le_mul dp hh
  have dpos : 0<D := by omega
  have fac : 0<4*D*a^2 := by positivity
  have pos := Nat.mul_le_mul_right (4*D*a^2) wt
  refine ⟨by omega,?_,⟩
  constructor
  · intro equality
    have e : D*h^2*(4*D*a^2)=20*(4*D*a^2) := by omega
    have q := Nat.eq_of_mul_eq_mul_right fac e
    have d4 := Nat.mul_le_mul_left D hh
    have h5 := Nat.mul_le_mul_right (h^2) dp
    constructor
    · omega
    · nlinarith
  · rintro ⟨rfl,rfl⟩
    norm_num at rem
    omega

/-- Every prime value on the equality parabola has an explicit strict triple. -/
theorem extremizers (j p : ℕ) (eq : p+23=720*(j+1)^2) :
    let a := 6*j+5
    let b := 6*j+7
    Sol p (5*a*b) (20*p*(j+1)*a) (20*p*(j+1)*b) := by
  dsimp
  have ep : p=720*j^2+1440*j+697 := by nlinarith only [eq]
  rw [ep]
  refine ⟨by positivity,?_,?_,?_⟩
  · nlinarith [Nat.zero_le (j^2),Nat.zero_le (j^3),Nat.zero_le (j^4)]
  · nlinarith [Nat.zero_le (j^2),Nat.zero_le (j^3)]
  · push_cast
    field_simp
    ring

private def Bound (p y : ℤ) := 0 ≤ p*(p+23)-6*y ∧
    20*p^2*(p+23) ≤ (p*(p+23)-6*y)^2

private theorem coarse (p y : ℕ) (large : 73≤p) (low : 9*y≤p*(p+3)) :
    Bound p y := by
  have P : (73:ℤ)≤p := by exact_mod_cast large
  have L : (9:ℤ)*y≤p*(p+3) := by exact_mod_cast low
  let v : ℤ := p*(p+23)-6*y
  have pos : 0≤(p:ℤ)*(p+63) := by positivity
  have gap : (p:ℤ)*(p+63)≤3*v := by dsimp [v]; nlinarith only [L]
  have sq := mul_self_le_mul_self pos gap
  have est : (180:ℤ)*(p+23)≤(p+63:ℤ)^2 := by
    nlinarith [mul_nonneg (show (0:ℤ)≤p-73 by omega) (show (0:ℤ)≤p by positivity)]
  have scale := mul_le_mul_of_nonneg_left est (sq_nonneg (p:ℤ))
  change 0≤v ∧ _≤v^2
  exact ⟨by omega,by nlinarith only [sq,scale]⟩

/-- The upper envelope for the middle denominator of every strict hard-prime triple. -/
theorem every (p x y z : ℕ) (prime : p.Prime) (hard : p%24=1)
    (sol : Sol p x y z) :
    0 ≤ (p:ℤ)*(p+23)-6*y ∧
    20*(p:ℤ)^2*(p+23) ≤ ((p:ℤ)*(p+23)-6*y)^2 := by
  have large : 73≤p := by
    by_contra! h
    have vals : p=1 ∨ p=25 ∨ p=49 := by omega
    rcases vals with rfl|rfl|rfl <;> exact absurd prime (by decide)
  have half := first_below_half p x y z prime (by omega) sol
  obtain ⟨xp,xy,yz,frac⟩ := sol
  have yp : 0<y := by omega
  have zp : 0<z := by omega
  have pp := prime.pos
  have cross := frac
  field_simp at cross
  norm_cast at cross
  have lo : p<4*x := by
    by_contra! h
    have bound := Nat.mul_le_mul_right (y*z) h
    nlinarith [Nat.mul_pos (Nat.mul_pos pp xp) yp]
  let s := 4*x-p
  have sh : 4*x=p+s := by dsimp [s]; omega
  have residual : s*y*z=p*x*(y+z) := by
    nlinarith only [cross,congrArg (·*(y*z)) sh]
  change Bound p y
  by_cases other : s≠3
  · have seven : 7≤s := by omega
    have less : s*y<2*(p*x) := by
      have h := Nat.mul_lt_mul_of_pos_left yz (Nat.mul_pos pp xp)
      exact Nat.lt_of_mul_lt_mul_right (show (s*y)*z<(2*(p*x))*z by nlinarith only [residual,h])
    apply coarse _ _ large
    by_contra! bad
    have h := Nat.mul_lt_mul_of_pos_right bad (show 0<s by omega)
    have cross' := congrArg (p * ·) sh
    have key : 9*p≤s*(2*p-3) := by
      have c : 2*p-3+3=2*p := by omega
      nlinarith only [Nat.mul_le_mul_right (2*p-3) seven,c,large]
    have K := Nat.mul_le_mul_left p key
    have adj := congrArg (·*(p*s)) (show 2*p-3+3=2*p by omega)
    nlinarith only [h,less,cross',K,adj,Nat.zero_le (p^2)]
  · have three : s=3 := by omega
    let g := y.gcd z
    let a := y/g
    let b := z/g
    have gp : 0<g := Nat.gcd_pos_of_pos_left z yp
    have ya : a*g=y := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have zb : b*g=z := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    have ab : a<b := Nat.lt_of_mul_lt_mul_right (ya ▸ zb ▸ yz : a*g<b*g)
    have ap : 0<a := Nat.pos_of_mul_pos_right (ya ▸ yp : 0<a*g)
    have bp : 0<b := by omega
    have cp : a.Coprime b := Nat.coprime_div_gcd_div_gcd gp
    have sol' : Sol p x (g*a) (g*b) := by simpa [Nat.mul_comm g,ya,zb] using
      (show Sol p x y z from ⟨xp,xy,yz,frac⟩)
    obtain ⟨dvd,sum⟩ := (Ratios.reduced_ratio p x s a b prime (by omega) (by omega)
      sh ap ab cp).1 ⟨g,sol'⟩
    have eq : 3*y*b=p*x*(a+b) := by
      apply Nat.eq_of_mul_eq_mul_right gp
      calc
        _ = 3*y*z := by rw [Nat.mul_assoc,zb]
        _ = p*x*(y+z) := three ▸ residual
        _ = _ := by rw [←ya,←zb]; ring
    by_cases divides : p ∣ a*b
    · have bf : p ∣ b := by
        rcases prime.dvd_mul.mp divides with h|h
        · have u := Nat.le_of_dvd ap h
          have v := Nat.le_of_dvd (Nat.mul_pos pp xp) dvd
          nlinarith only [Nat.mul_le_mul_right b u,v, Nat.mul_lt_mul_of_pos_left (show x<b by omega) pp]
        · exact h
      have bbig := Nat.le_of_dvd bp bf
      have hh := Nat.le_of_dvd (Nat.mul_pos pp xp) dvd
      have small : a≤x := Nat.le_of_mul_le_mul_left
        (show p*a≤p*x by nlinarith only [hh,Nat.mul_le_mul_left a bbig]) pp
      apply coarse _ _ large
      apply Nat.le_of_mul_le_mul_right (c:=b)
      · have comp := Nat.mul_le_mul_left (p*x) (show 3*a≤b by omega)
        nlinarith only [eq,comp,congrArg (·*(p*b)) (three ▸ sh : 4*x=p+3)]
      · omega
    · have ax := (prime.coprime_iff_not_dvd.mpr divides).symm.dvd_of_dvd_mul_left dvd
      obtain ⟨D,hD⟩ := ax
      have prod : (D*a*b)%6=1 := by
        have rev : D*a*b=x := by rw [hD]; ring
        rw [rev]; omega
      obtain ⟨dr,ar,br⟩ := row_residues D a b prod (Nat.dvd_iff_mod_eq_zero.mp (three ▸ sum))
      let h := b-a
      have bh : b=a+h := by dsimp [h]; omega
      let U := D*a*h
      have scale : 4*D*a*(a+h)=p+3 := by rw [←bh,←three,←sh,hD]; ring
      have bound := (sharp_bound p D a h U ap (by omega) (by dsimp [h]; omega) scale rfl).1
      have ey : 3*y=p*(2*x-U) := by
        have aux : x+ D*a*a+U=2*x := by dsimp [U]; rw [hD,bh]; ring
        have er : 2*x-U=x+D*a*a := by omega
        apply Nat.eq_of_mul_eq_mul_right bp
        rw [er,eq,hD]
        ring
      have id : p*(p+23)=6*y+2*p*(U+10) := by
        have aux : U≤2*x := by dsimp [U]; rw [hD,bh]; nlinarith
        have sub := congrArg (p * ·) (Nat.sub_add_cancel aux)
        nlinarith only [ey,sub,congrArg (p * ·) sh,three]
      have I : (p:ℤ)*(p+23)=6*y+2*p*(U+10) := by exact_mod_cast id
      have B : (5:ℤ)*(p+3)≤(U:ℤ)^2+20*U := by exact_mod_cast bound
      have fact := mul_le_mul_of_nonneg_left B (sq_nonneg (p:ℤ))
      unfold Bound
      rw [I]
      constructor
      · nlinarith only [show (0:ℤ)≤2*p*(U+10) by positivity]
      · nlinarith only [fact]

#print axioms row_residues
#print axioms sharp_bound
#print axioms extremizers
#print axioms every
end ErdosStrausOrdered.MiddleEnvelope
