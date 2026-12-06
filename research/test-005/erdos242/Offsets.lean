import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Erdős–Straus #242. For a first denominator x with 4x=n+s, try
remaining denominators n*u and n*v. Their equation reduces to s*u*v=x*(u+v).
We separate the offsets s=3 and s=7 on an infinite family. -/
namespace ErdosStrausOffsets

theorem reduced_iff (n s x u v : ℕ) (hn : 0 < n) (hx : 0 < x)
    (hu : 0 < u) (hv : 0 < v) (off : 4*x=n+s) :
    ((4/n : ℚ) = 1/x + 1/(n*u : ℕ) + 1/(n*v : ℕ)) ↔ s*u*v=x*(u+v) := by
  have off' : (4:ℚ)*x=n+s := by exact_mod_cast off
  push_cast
  field_simp
  constructor
  · intro h
    have e : (s:ℚ)*u*v=x*(u+v) := by
      nlinarith [congrArg (fun w : ℚ => w*u*v) off']
    exact_mod_cast e
  · intro h
    have e : (s:ℚ)*u*v=x*(u+v) := by exact_mod_cast h
    nlinarith [congrArg (fun w : ℚ => w*u*v) off']

private theorem offset_three_factor (x u v : ℕ) (hx : 0<x) (hu : 0<u) (hv : 0<v)
    (eqn : 3*u*v=x*(u+v)) : ∃ d, d+x=3*u ∧ d ∣ x*x := by
  have h₁ : x ≤ 3*u := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right v h.le, Nat.mul_pos hx hu]
  have h₂ : x ≤ 3*v := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right u h.le, Nat.mul_pos hx hv]
  let d := 3*u-x
  let e := 3*v-x
  have hd : d+x=3*u := Nat.sub_add_cancel h₁
  have he : e+x=3*v := Nat.sub_add_cancel h₂
  have product : d*e=x*x := by
    nlinarith [congrArg (fun w : ℕ => w*(e+x)) hd,
      congrArg (fun w : ℕ => w*(3*u)) he,
      congrArg (fun w : ℕ => w*x) hd, congrArg (fun w : ℕ => w*x) he]
  exact ⟨d,hd,e,product.symm⟩

private theorem prime_two_mod_three (n : ℕ) :
    n%3=2 → ∃ q, q.Prime ∧ q ∣ n ∧ q%3=2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    by_cases h₂ : p%3=2
    · exact ⟨p,hp,dvd_mul_right _ _,h₂⟩
    · have h₀ : p%3<3 := Nat.mod_lt _ (by decide)
      rw [Nat.mul_mod] at h
      have ha : a%3=2 := by
        rcases (show p%3=0 ∨ p%3=1 by omega) with hz | ho
        · simp [hz] at h
        · simpa [ho] using h
      obtain ⟨q,hq,hdvd,hr⟩ := ih ha
      exact ⟨q,hq,dvd_trans hdvd (dvd_mul_left _ _),hr⟩

/-- Exact factor test for the offset-three reduced equation when x is 1 mod 3. -/
theorem offset_three_iff (x : ℕ) (hr : x%3=1) :
    (∃ u v : ℕ, 0<u ∧ u<v ∧ 3*u*v=x*(u+v)) ↔
      ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ q%3=2 := by
  constructor
  · rintro ⟨u,v,hu,hv,eqn⟩
    obtain ⟨d,hd,hdvd⟩ := offset_three_factor x u v (by omega) hu (by omega) eqn
    obtain ⟨q,hq,hqd,hqr⟩ := prime_two_mod_three d (by omega)
    have hqx := hq.dvd_mul.mp (dvd_trans hqd hdvd)
    exact ⟨q,hq,hqx.elim id id,hqr⟩
  · rintro ⟨q,hq,⟨m,hm⟩,hqr⟩
    let h := (q+1)/3
    have factor : q+1=3*h := by dsimp [h]; omega
    have hpos : 0<h := by have := hq.two_le; omega
    have mpos : 0<m := by by_contra! hz; simp [show m=0 by omega] at hm; omega
    have base := Nat.mul_pos mpos hpos
    refine ⟨m*h,m*h*q,base,?_,?_⟩
    · have := Nat.mul_lt_mul_of_pos_left hq.one_lt base
      omega
    · nlinarith [congrArg (fun w : ℕ => w*(m*m*h*q)) factor,
        congrArg (fun w : ℕ => w*(m*h+m*h*q)) hm]

/-- For x a power of a prime 1 mod 3, the offset-three reduced equation is impossible. -/
theorem offset_three_obstruction (p m u v : ℕ) (hp : p.Prime) (hr : p ≡ 1 [MOD 3])
    (hu : 0 < u) (hv : 0 < v) : 3*u*v ≠ p^m*(u+v) := by
  let x := p^m
  have hx : 0 < x := pow_pos hp.pos _
  change 3*u*v ≠ x*(u+v)
  intro eqn
  obtain ⟨d,hd,hdvd⟩ := offset_three_factor x u v hx hu hv eqn
  have dvd : d ∣ p^(m+m) := by simpa [x,pow_add] using hdvd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp dvd
  have allpow (k : ℕ) : p^k % 3 = 1 := by simpa [Nat.ModEq] using hr.pow k
  have hd' : d%3=1 := hj ▸ allpow j
  have hx' : x%3=1 := allpow m
  omega

/-- If x=m*q and q+1=s*h, the two scaled denominators have ratio q. -/
theorem divisor_family (n s m q h : ℕ) (hm : 0<m) (hq : 1<q) (hh : 0<h)
    (hn : s<n) (off : 4*(m*q)=n+s) (factor : q+1=s*h) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x<y ∧ y<z ∧ (4/n : ℚ)=1/x+1/y+1/z := by
  have hn' : 0<n := by omega
  have hq' : 0<q := by omega
  have prod : 0 < m*h := Nat.mul_pos hm hh
  refine ⟨m*q,n*(m*h),n*(m*h*q),Nat.mul_pos hm hq',?_,?_,?_⟩
  · nlinarith [Nat.mul_lt_mul_of_pos_right hn prod,
      congrArg (fun w : ℕ => w*m) factor]
  · have := Nat.mul_lt_mul_of_pos_left hq (Nat.mul_pos hn' prod)
    nlinarith
  · apply (reduced_iff n s (m*q) (m*h) (m*h*q) hn' (by positivity)
       prod (by positivity) off).2
    nlinarith [congrArg (fun w : ℕ => w*(m*m*h*q)) factor]

/-- Every x=13m at offset seven gives an ordered decomposition. -/
theorem offset_seven (m : ℕ) (hm : 0<m) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x<y ∧ y<z ∧
      (4/(52*m-7 : ℕ) : ℚ)=1/x+1/y+1/z := by
  apply divisor_family (52*m-7) 7 m 13 2 hm (by decide) (by decide) <;> omega

/-- x=103^(2t+1) is obstructed at offset three, but x+1 works at offset seven. -/
theorem separated_family (t : ℕ) :
    let a : ℕ := 103^(2*t+1)
    let n : ℕ := 4*a-3
    n%24=1 ∧
    (∀ u v : ℕ, 0<u → 0<v → (4/n : ℚ) ≠ 1/a+1/(n*u : ℕ)+1/(n*v : ℕ)) ∧
    (∃ x y z : ℕ, 1 ≤ x ∧ x<y ∧ y<z ∧ (4/n : ℚ)=1/x+1/y+1/z) := by
  dsimp only
  let b := (103^2 : ℕ)^t
  have split : (103:ℕ)^(2*t+1)=b*103 := by rw [pow_succ,pow_mul]
  have hb : 0<b := by dsimp [b]; positivity
  have mod6 : b%6=1 := by
    simpa [b,Nat.ModEq] using (show (103:ℕ)^2 ≡ 1 [MOD 6] by decide).pow t
  have mod13 : b%13=1 := by
    simpa [b,Nat.ModEq] using (show (103:ℕ)^2 ≡ 1 [MOD 13] by decide).pow t
  refine ⟨by rw [split]; omega, ?_, ?_⟩
  · intro u v hu hv eqn
    apply offset_three_obstruction 103 (2*t+1) u v (by decide) (by decide) hu hv
    apply (reduced_iff (4*103^(2*t+1)-3) 3 (103^(2*t+1)) u v (by rw [split]; omega) (by positivity) hu hv
      (by rw [split]; omega)).mp eqn
  · rw [split]
    let m := (b*103+1)/13
    have eqm : b*103+1=13*m := by dsimp [m]; omega
    rw [show 4*(b*103)-3=52*m-7 by omega]
    exact offset_seven m (by omega)

#print axioms offset_three_iff
#print axioms reduced_iff
#print axioms offset_three_obstruction
#print axioms divisor_family
#print axioms offset_seven
#print axioms separated_family
end ErdosStrausOffsets
