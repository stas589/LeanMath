import OrderedFactors
import Mathlib.Tactic
namespace ErdosStrausOrdered.Cubes
abbrev Has (n : ℕ) := ∃ x y z, Sol n x y z

private theorem scale (n k : ℕ) (hk : 0<k) (sol : Has n) : Has (n*k) := by
  obtain ⟨x,y,z,hx,hy,hz,h⟩:=sol
  refine ⟨x*k,y*k,z*k,Nat.mul_pos hx hk,Nat.mul_lt_mul_of_pos_right hy hk,
    Nat.mul_lt_mul_of_pos_right hz hk,?_⟩
  simp only [Nat.cast_mul,←div_div,h,add_div]

private theorem at17 (k : ℕ) : Has (20*k+17) := by
  refine ⟨5*(k+1),5*(k+1)*(7*k+6),5*(20*k+17)*(7*k+6),by positivity,by nlinarith,by nlinarith,?_⟩
  push_cast
  field_simp
  ring

private theorem at13 (k : ℕ) : Has (20*k+13) := by
  refine ⟨5*(k+1),5*(k+1)*(3*k+2),5*(20*k+13)*(3*k+2),by positivity,by nlinarith,by nlinarith,?_⟩
  push_cast
  field_simp
  ring

private theorem odd_three (k : ℕ) : Has (4*k+3) := by
  let m:=(4*k+3)*(k+1)
  refine ⟨k+1,m+1,m*(m+1),by omega,?_,?_,?_⟩
  · dsimp [m]; nlinarith
  · have hm : 2≤m := by dsimp [m]; nlinarith
    nlinarith [Nat.mul_le_mul_right (m+1) hm]
  · dsimp [m]; push_cast; field_simp; ring

private theorem even_input (k : ℕ) (h : 2≤k) : Has (2*k) := by
  refine ⟨k,k+1,k*(k+1),by omega,by omega,?_,?_⟩
  · nlinarith [Nat.mul_le_mul_right (k+1) h]
  · push_cast
    have hh : (k:ℚ)≠0 := by positivity
    field_simp
    ring

private theorem cube_mod (k : ℕ) :
    (1+(4*k)^3)%20=17 ∨ (1+(4*k)^3)%20=13 ∨ (1+(4*k)^3)%5=0 ∨
    (16*k*k+1-4*k)%20=13 ∨ (4*k)%5=0 := by
  have bound : k%5<5 := Nat.mod_lt _ (by decide)
  let v:=k/5
  have e : k=k%5+5*v := (Nat.mod_add_div k 5).symm
  interval_cases h : k%5 <;> rw [e] <;>
    first | left; ring_nf; omega | right; left; ring_nf; omega |
      right; right; left; ring_nf; omega | right; right; right; left; ring_nf; omega |
      right; right; right; right; ring_nf; omega

theorem cube_nonmultiple_five (t : ℕ) (large : 1<t) (ht : t%5≠0) : Has (1+t^3) := by
  let F:=t^2+1-t
  have bound : t≤t^2+1 := by nlinarith
  have fe : F+t=t^2+1 := Nat.sub_add_cancel bound
  have fp : 0<F := by nlinarith only [fe, sq_nonneg (t-1:ℤ), large, Nat.le_mul_self t]
  have factor : 1+t^3=(t+1)*F := by nlinarith [congrArg (·*t) fe]
  by_cases odd : t%2=1
  · apply (show Has (2*((1+t^3)/2)) → Has (1+t^3) by
           have e : (1+t^3)%2=0 := by simp [Nat.add_mod,Nat.pow_mod t 3,odd]
           rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero e)]; exact id)
    apply even_input
    have : 1<t^3 := by nlinarith [Nat.pow_le_pow_left (by omega : 2≤t) 3]
    have : 2^3≤t^3 := Nat.pow_le_pow_left (by omega) _
    omega
  by_cases two : t%4=2
  · rw [factor,show t+1=4*((t+1)/4)+3 by omega]
    exact scale _ _ fp (odd_three _)
  let k:=t/4
  have tk : t=4*k := by dsimp [k];omega
  rcases cube_mod k with a|b|c|f|h
  · rw [←tk] at a
    rw [show 1+t^3=20*((1+t^3)/20)+17 by omega]
    exact at17 _
  · rw [←tk] at b
    rw [show 1+t^3=20*((1+t^3)/20)+13 by omega]
    exact at13 _
  · rw [←tk] at c
    have e:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero c)
    rw [←e]
    apply scale _ _ (by omega)
    exact ⟨2,4,20,by norm_num [Sol]⟩
  · have res : F%20=13 := by
      dsimp [F];rw [tk,show (4*k)^2=16*k*k by ring];exact f
    rw [factor,mul_comm,show F=20*(F/20)+13 by omega]
    exact scale _ _ (by omega) (at13 _)
  · exact (ht (tk ▸ h)).elim

#print axioms cube_nonmultiple_five
end ErdosStrausOrdered.Cubes
