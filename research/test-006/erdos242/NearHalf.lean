import PrimeRange

namespace ErdosStrausOrdered

/-- Sharpness of the uniform p/2 bound over *all* strict solutions,
even for arbitrarily large prime inputs 1 modulo 24. -/
theorem primes_near_half (L T : ℕ) :
    ∃ p x y z : ℕ, p.Prime ∧ T<p ∧ p%24=1 ∧ Sol p x y z ∧
      0<p-2*x ∧ L*(p-2*x)<p := by
  let k := L+1
  let a := 6*k-1
  let b := 6*k+1
  have ap : 0<a := by dsimp [a,k]; omega
  have bp : 0<b := by dsimp [b]; omega
  have aa : a+1=6*k := by dsimp [a,k]; omega
  have bb : b=6*k+1 := rfl
  have prod : a*b+1=36*k^2 := by rw [bb]; nlinarith [congrArg (fun v : ℕ => v*(6*k)) aa]
  have prodZ : (a:ℤ)*b+1=36*(k:ℤ)^2 := by exact_mod_cast prod
  let A : ℤ := 1-48*(k:ℤ)^2
  have cop24 : IsCoprime A (24:ℤ) := ⟨1,2*(k:ℤ)^2,by dsimp [A]; ring⟩
  have copab : IsCoprime A ((a:ℤ)*b) := ⟨-3,-4,by dsimp [A]; linarith⟩
  have cop : IsCoprime A ((24*(a*b):ℕ):ℤ) := by simpa using cop24.mul_right copab
  obtain ⟨p,high,hp,cong⟩ := Nat.forall_exists_prime_gt_and_zmodEq (T+12*k)
    (q:=24*(a*b)) (by positivity) cop
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp cong
  push_cast at hw
  change 1-48*(k:ℤ)^2-p=24*(a*b)*w at hw
  have m24 : p ≡ 1 [MOD 24] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨2*(k:ℤ)^2+a*b*w,?_⟩
    push_cast
    linarith
  have dvZ : 4*((a:ℤ)*b) ∣ 3*(p:ℤ)+1 := ⟨-1-18*w,by nlinarith⟩
  have dv : 4*(a*b) ∣ 3*p+1 := by exact_mod_cast dvZ
  obtain ⟨c,hc⟩ := dv
  have cp : 0<c := by by_contra! h; simp [show c=0 by omega] at hc
  let g := 4*k*c
  have kp : 0<k := by dsimp [k]; omega
  have gp : 0<g := by dsimp [g]; positivity
  have pp := hp.pos
  have ab : a<b := by omega
  have right : g*b<p*(a*b*c) := by
    have low : 4*k<p*a := by have := Nat.mul_le_mul_left p ap; omega
    have h := Nat.mul_lt_mul_of_pos_right low (Nat.mul_pos bp cp)
    dsimp [g]; nlinarith
  have sol : Sol p (g*a) (g*b) (p*(a*b*c)) := by
    refine ⟨Nat.mul_pos gp ap,Nat.mul_lt_mul_of_pos_left ab gp,right,?_⟩
    have ident : (4:ℚ)*a*b*c=3*p+1 := by
      exact_mod_cast (show 4*a*b*c=3*p+1 by nlinarith)
    have sum : (a:ℚ)+b=12*k := by exact_mod_cast (show a+b=12*k by omega)
    dsimp [g]
    push_cast
    field_simp
    linear_combination (4*(k:ℚ))*ident - (p:ℚ)*sum
  have below := first_below_half _ _ _ _ hp (by omega) sol
  have rel : b*(p-2*(g*a)) + 2*k = p := by
    have t : p-2*(g*a)+2*(g*a)=p := by omega
    have tm := congrArg (fun u : ℕ => b*u) t
    have h := congrArg (fun u : ℕ => (6*k+1)*u) hc
    dsimp [g] at *
    rw [bb] at *
    nlinarith
  have dpos : 0<p-2*(g*a) := by omega
  have Lb : L<b := by dsimp [k] at *; omega
  have strict := Nat.mul_lt_mul_of_pos_right Lb dpos
  exact ⟨p,g*a,g*b,p*(a*b*c),hp,by omega,m24,sol,dpos,by omega⟩

#print axioms primes_near_half
end ErdosStrausOrdered
