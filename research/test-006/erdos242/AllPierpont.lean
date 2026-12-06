import OrderedFactors
import Mathlib.Tactic

set_option exponentiation.threshold 20000

namespace ErdosStrausOrdered.AllPierpont

abbrev Has (n : ℕ) := ∃ x y z, Sol n x y z

private theorem from_factors (N m s D E : ℕ) (large : s<N) (sp : 0<s)
    (sh : 4*m=N+s) (prod : D*E=(N*m)^2)
    (hd : s ∣ N*m+D) (he : s ∣ N*m+E) (unequal : ¬ s ∣ 2*(N*m)) : Has N := by
  have mp : 0<m := by omega
  have np : 0<N := by omega
  have low := Nat.mul_lt_mul_of_pos_right large mp
  have ne : D≠E := by
    rintro rfl
    have eq : D=N*m := by
      rcases lt_trichotomy D (N*m) with h|h|h
      · have := Nat.pow_lt_pow_left h (by decide : 2≠0); nlinarith only [this,prod]
      · exact h
      · have := Nat.pow_lt_pow_left h (by decide : 2≠0); nlinarith only [this,prod]
    apply unequal
    simpa [eq,two_mul] using hd
  refine ⟨m, (fixed_first N m s np mp sp sh).2 ?_⟩
  rcases lt_or_gt_of_ne ne with de|ed
  · exact ⟨D,E,prod,de,by omega,hd,he⟩
  · exact ⟨E,D,by simpa [Nat.mul_comm] using prod,ed,by omega,he,hd⟩

private theorem affine_row (s f z w i j r t₀ k : ℕ) (iz : i≤2) (jz : j≤2)
    (rs : s<r) (sp : 0<s) (shift : 4*f*t₀=r+s) (pair : z*w=f^2)
    (hd : s ∣ r*(f*t₀)+z*t₀^i*r^j)
    (he : s ∣ r*(f*t₀)+w*t₀^(2-i)*r^(2-j))
    (distinct : ¬ s ∣ 2*(r*(f*t₀))) : Has (4*f*s*k+r) := by
  let N:=4*f*s*k+r
  let t:=s*k+t₀
  let m:=f*t
  have nt : N ≡ r [MOD s] := by
    dsimp [N]
    rw [show 4*f*s*k=s*(4*f*k) by ring]
    simp [Nat.ModEq, Nat.add_mod]
  have tt : t ≡ t₀ [MOD s] := by simp [t,Nat.ModEq,Nat.add_mod]
  have mt := tt.mul_left f
  have ntm : N*m ≡ r*(f*t₀) [MOD s] := nt.mul mt
  have first := ntm.add (((tt.pow i).mul_left z).mul (nt.pow j))
  have second := ntm.add (((tt.pow (2-i)).mul_left w).mul (nt.pow (2-j)))
  have two := ntm.mul_left 2
  apply from_factors N m s (z*t^i*N^j) (w*t^(2-i)*N^(2-j)) (by dsimp [N];omega) sp
  · dsimp [m,N,t]; nlinarith only [shift]
  · have hh : t^i*t^(2-i)=t^2 := by rw [←pow_add]; congr 1; omega
    have nn : N^j*N^(2-j)=N^2 := by rw [←pow_add]; congr 1; omega
    calc z*t^i*N^j*(w*t^(2-i)*N^(2-j)) = (z*w)*(t^i*t^(2-i))*(N^j*N^(2-j)) := by ring
         _ = (N*m)^2 := by rw [pair,hh,nn]; dsimp [m]; ring
  · exact Nat.modEq_zero_iff_dvd.mp (first.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  · exact Nat.modEq_zero_iff_dvd.mp (second.trans (Nat.modEq_zero_iff_dvd.mpr he))
  · intro h
    exact distinct (Nat.modEq_zero_iff_dvd.mp (two.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)))

private theorem fixed_power {M C B : ℕ} (h : C*B ≡ C [MOD M]) (k : ℕ) :
    C*B^k ≡ C [MOD M] := by
  induction k with
  | zero => simp only [pow_zero,mul_one]; rfl
  | succ k ih => rw [pow_succ,←mul_assoc]; exact (ih.mul_right B).trans h

private theorem regroup (x y z w : ℕ) : x*y*(z*w)=(x*z*y)*w := by ring

private theorem exponent_row (a M r i j : ℕ) (mr : r<M)
    (base : 1+2^a*3^433 ≡ r [MOD M])
    (h₂ : (2^a*3^433)*2^5040 ≡ 2^a*3^433 [MOD M])
    (h₃ : (2^a*3^433)*3^5040 ≡ 2^a*3^433 [MOD M])
    (h : ∀ k, Has (M*k+r)) : Has (1+2^(a+5040*i)*3^(433+5040*j)) := by
  let N:=1+2^(a+5040*i)*3^(433+5040*j)
  have he : N ≡ r [MOD M] := by
    dsimp [N]
    rw [pow_add,pow_add,pow_mul,pow_mul]
    rw [regroup (2^a) ((2^5040)^i) (3^433) ((3^5040)^j)]
    exact ((((fixed_power h₂ i).mul_right _).trans (fixed_power h₃ j)).add_left 1).trans base
  have eq : N%M=r := by simpa [Nat.ModEq,Nat.mod_eq_of_lt mr] using he
  have splitEq := Nat.mod_add_div N M
  rw [eq,add_comm] at splitEq
  change Has N
  rw [←splitEq]
  exact h _


theorem class_1008 (u v : ℕ) : Has (1+2^(1008+5040*u)*3^(433+5040*v)) := by
  apply exponent_row 1008 61755255744 25727811841 u v (by decide) (by decide) (by decide) (by decide)
  intro k
  exact affine_row 3534527 4368 2548 7488 0 1 25727811841 1472719 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem class_3528 (u v : ℕ) : Has (1+2^(3528+5040*u)*3^(433+5040*v)) := by
  apply exponent_row 3528 17384800944 4886462977 u v (by decide) (by decide) (by decide) (by decide)
  intro k
  exact affine_row 1263 3441172 362 32711781032 1 2 4886462977 355 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem class_4788 (u v : ℕ) : Has (1+2^(4788+5040*u)*3^(433+5040*v)) := by
  apply exponent_row 4788 108294823560 55590234529 u v (by decide) (by decide) (by decide) (by decide)
  intro k
  exact affine_row 30135 898414 103499 7798604 1 0 55590234529 15469 k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

#print axioms class_1008
#print axioms class_3528
#print axioms class_4788
end ErdosStrausOrdered.AllPierpont
