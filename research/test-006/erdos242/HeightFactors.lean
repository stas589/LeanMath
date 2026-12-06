import LargestDenominator

namespace ErdosStrausOrdered.HeightFactors

/-- At fixed h a single factor pair gives a solution exactly when the
first factor index A satisfies h | A². -/
theorem reconstruct (p A B h : ℕ) (ap : 0<A) (ab : A<B) (hp : 0<h)
    (pair : p*h+A+B=4*A*B) :
    (∃ x : ℕ, x*h=A*B ∧ Sol p x (p*A) (p*B)) ↔ h ∣ A^2 := by
  have bp : 0<B := by omega
  have mod := congrArg (Nat.cast : ℕ → ZMod h) pair
  push_cast at mod
  simp only [ZMod.natCast_self,mul_zero,zero_add] at mod
  constructor
  · rintro ⟨x,xe,_⟩
    have e := congrArg (Nat.cast : ℕ → ZMod h) xe
    push_cast at e
    simp only [ZMod.natCast_self,mul_zero] at e
    apply (ZMod.natCast_eq_zero_iff ..).1
    push_cast
    linear_combination (A:ZMod h)*mod + (1-4*(A:ZMod h))*e
  · intro dv
    have z := (ZMod.natCast_eq_zero_iff ..).2 dv
    push_cast at z
    have d : h ∣ A*B := (ZMod.natCast_eq_zero_iff ..).1 (by
      push_cast
      linear_combination (A:ZMod h)*mod + (4*(B:ZMod h)-1)*z)
    obtain ⟨x,hx⟩ := d
    have xp : 0<x := by by_contra! h; simp [show x=0 by omega,ap.ne',bp.ne'] at hx
    have bph : B<p*h := by nlinarith [Nat.mul_le_mul_right B (show 1≤A by omega)]
    have pp : 0<p := by by_contra! h; simp [show p=0 by omega] at bph
    have xy : x<p*A := by
      apply (Nat.mul_lt_mul_right hp).mp
      nlinarith only [hx,ap,Nat.mul_lt_mul_of_pos_left bph ap]
    refine ⟨x,by simpa [mul_comm] using hx.symm,xp,xy,Nat.mul_lt_mul_of_pos_left ab pp,?_⟩
    push_cast
    field_simp
    norm_cast
    nlinarith only [congrArg (x*·) pair,congrArg (p*·) hx]

private theorem height_compare (x m A h t b : ℕ)
    (bp : 0<b) (bm : b≤m) (mx : m<x)
    (prod : m*h=A^2) (sum : t*A=x+m) :
    b*t^2*h≤(x+b)^2 := by
  have mm : 0<m := by omega
  apply (mul_le_mul_iff_right₀ mm).mp
  have calc1 : m*(b*t^2*h)=b*(x+m)^2 := by
    calc
      _ = b*t^2*(m*h) := by ring
      _ = b*(t*A)^2 := by rw [prod]; ring
      _ = _ := by rw [sum]
  rw [calc1]
  obtain ⟨j,mj⟩ := Nat.exists_eq_add_of_le bm
  have pos := Nat.mul_le_mul (show m≤x by omega) (show b≤x by omega)
  nlinarith only [congrArg (·*(x^2)) mj,congrArg (·*(m*b)) mj,
    Nat.mul_le_mul_left j (show m*b≤x^2 by simpa [pow_two] using pos)]

/-- A sharp bound on the height of every factor certificate at a hard prime. -/
theorem height_bound (p A B h x : ℕ) (pr : p%24=1)
    (ap : 0<A) (ab : A<B) (hp : 0<h) (pair : p*h+A+B=4*A*B)
    (xe : x*h=A*B) :
    720*h≤(p+23)^2 := by
  have bp : 0<B := by omega
  have delta : p<4*x := by
    by_contra! w
    nlinarith only [Nat.mul_le_mul_right h w,pair,xe,ap,Nat.zero_le B]
  let t := 4*x-p
  have tx : p+t=4*x := by dsimp [t]; omega
  have ts : t*h=A+B := by nlinarith only [congrArg (·*h) tx,pair,xe]
  have sub : x<t*A := by
    by_contra! w
    nlinarith only [Nat.mul_le_mul_right h w,congrArg (A*·) ts,xe,Nat.mul_pos ap ap]
  let m := t*A-x
  have sum : t*A=x+m := by dsimp [m]; omega
  have mh : m*h=A^2 := by nlinarith only [congrArg (·*h) sum,congrArg (A*·) ts,xe]
  have mx : m<x := by
    apply (Nat.mul_lt_mul_right hp).mp
    nlinarith only [mh,xe,Nat.mul_lt_mul_of_pos_left ab ap]
  have tr : t%4=3 := by omega
  by_cases t3 : t=3
  · rw [t3] at sum
    have xodd : x%6=1 := by omega
    have min : 5≤m := by
      by_contra! w
      have m2 : m=2 := by omega
      have amod := congrArg (·%2) mh
      rw [m2,Nat.mul_mod,Nat.pow_mod] at amod
      have oddA : A%2=1 := by omega
      simp [oddA] at amod
    have w := height_compare x m A h 3 5 (by decide) min mx mh sum
    nlinarith only [w,congrArg (·^2) (show p+23=4*(x+5) by omega)]
  · have mp : 0<m := by dsimp [m]; omega
    have w := height_compare x m A h t 1 (by decide) mp mx mh sum
    have seven : 7≤t := by omega
    have scale : 7*(x+1)≤t*(p+11)/4 := by
      apply (Nat.le_div_iff_mul_le (by decide)).2
      nlinarith only [tx,Nat.mul_le_mul_right p seven,seven]
    have scale' : 28*(x+1)≤t*(p+11) := by omega
    have z := Nat.pow_le_pow_left scale' 2
    have tt : 0<t^2 := pow_pos (by omega) _
    apply (mul_le_mul_iff_right₀ tt).mp
    have wh := Nat.mul_le_mul_left 784 w
    nlinarith only [wh,z,Nat.zero_le (t^2*h),Nat.zero_le (t^2*p),Nat.zero_le (t^2)]

theorem attain (n : ℕ) :
    let p := 120*n+97
    let c := 2*n+2
    let b := 6*n+5
    let h := 5*c^2
    let A := 5*c
    let B := 5*c*b
    720*h=(p+23)^2 ∧ p*h+A+B=4*A*B ∧
      Sol p (5*b) (p*A) (p*B) := by
  dsimp only
  refine ⟨by ring,by ring,?_⟩
  let c := 2*n+2
  let b := 6*n+5
  have cp : 0<c := by dsimp [c]; omega
  have bb : 1<b := by dsimp [b]; omega
  have hpos : 0<5*c^2 := by positivity
  have ab : 5*c<5*c*b := by nlinarith only [Nat.mul_lt_mul_of_pos_left bb (by omega : 0<5*c)]
  obtain ⟨x,xe,sol⟩ := (reconstruct (120*n+97) (5*c) (5*c*b) (5*c^2)
    (by omega) ab hpos (by dsimp [b,c]; ring)).2 ⟨5,by ring⟩
  have xx : x=5*b := (Nat.mul_left_inj hpos.ne').1 (by convert xe using 1; ring)
  exact xx ▸ sol

#print axioms attain
#print axioms height_bound
#print axioms reconstruct
end ErdosStrausOrdered.HeightFactors
