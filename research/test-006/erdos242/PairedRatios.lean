import Mathlib

namespace ErdosStrausOrdered.PairedRatios

private theorem descent (k K : ℕ) (kpos : 0<k) (bound : k≤K) (a : ℕ) :
    ∀ b : ℕ, a≤b → a^2+b^2=k+K*a*b →
      ∃ r : ℕ, r^2=k ∧ r ∣ a ∧ r ∣ b := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ab eq
    by_cases zero : a=0
    · subst a
      exact ⟨b,by simpa using eq,dvd_zero _,dvd_refl _⟩
    have low : k≤K*a := by
      calc
        k ≤ K := bound
        _ = K*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left K (by omega)
    have up : b≤K*a := by
      by_contra! h
      have m := Nat.mul_le_mul_right b (show K*a+1≤b by omega)
      nlinarith only [eq,m,low,h,Nat.zero_le (a^2)]
    let c := K*a-b
    have sum : b+c=K*a := by dsimp [c]; omega
    have prod : a^2=k+b*c := by nlinarith only [eq,congrArg (·*b) sum]
    have ca : c<a := by
      by_contra! h
      nlinarith only [prod,Nat.mul_le_mul ab h,kpos]
    have next : c^2+a^2=k+K*c*a := by
      nlinarith only [prod,congrArg (·*c) sum]
    obtain ⟨r,rk,rc,ra⟩ := ih c ca a ca.le next
    exact ⟨r,rk,ra,by
      have h : r ∣ b+c := sum ▸ dvd_mul_of_dvd_right ra K
      exact (Nat.dvd_add_iff_left rc).2 h⟩

/-- Two divisors of the reduced sum cannot be reciprocal modulo 4ab
unless both are the full sum. -/
theorem rigidity (a b t u v : ℕ) (ap : 0<a) (ab : a≤b) (cop : a.Coprime b)
    (td : t ∣ a+b) (ud : u ∣ a+b) (vp : 0<v) (prod : t*u=1+4*a*b*v) :
    t=a+b ∧ u=a+b := by
  obtain ⟨i,hi⟩ := td
  obtain ⟨j,hj⟩ := ud
  let k := i*j
  have eq : (a+b)^2=k*(1+4*a*b*v) := by
    calc
      _ = (t*i)*(u*j) := by rw [←hi,←hj]; ring
      _ = k*(t*u) := by dsimp [k]; ring
      _ = _ := by rw [prod]
  have kp : 0<k := by by_contra! h; simp [show k=0 by omega] at eq; omega
  let K := 4*k*v-2
  have m := Nat.mul_le_mul_left k (show 1≤v by omega)
  have kk : K+2=4*k*v ∧ k≤K := by dsimp [K]; rw [Nat.mul_assoc]; simp only [Nat.mul_one] at m; omega
  have e : a^2+b^2=k+K*a*b := by nlinarith only [eq,congrArg (·*(a*b)) kk.1]
  obtain ⟨r,rk,ra,rb⟩ := descent k K kp kk.2 a b ab e
  have one : r=1 := Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd ra rb : r ∣ 1)
  have ij : i*j=1 := by simpa [one,k] using rk.symm
  have ii : i=1 := Nat.dvd_one.mp (ij ▸ dvd_mul_right i j : i ∣ 1)
  have jj : j=1 := by simpa [ii] using ij
  simp_all

#print axioms rigidity
end ErdosStrausOrdered.PairedRatios
