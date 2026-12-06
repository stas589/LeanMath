import Mathlib

namespace ErdosStrausOrdered.RatioSign

/-- Jacobi reciprocity for a negative discriminant -f with f=3 modulo 4. -/
theorem swap (n f : ℕ) (odd : Odd n) (three : f%4=3) :
    jacobiSym (-(f:ℤ)) n=jacobiSym n f := by
  rw [jacobiSym.neg _ odd]
  have no := Nat.odd_iff.mp odd
  have fo : Odd f := Nat.odd_iff.mpr (by omega)
  rcases (show n%4=1 ∨ n%4=3 by omega) with u|u
  · rw [jacobiSym.quadratic_reciprocity_one_mod_four u fo,ZMod.χ₄_nat_one_mod_four u]
    simp
  · rw [jacobiSym.quadratic_reciprocity_three_mod_four u three,ZMod.χ₄_nat_three_mod_four u]
    simp

theorem unit_sign (v f : ℕ) (vp : 0<v) (dv : 4*v ∣ f+1) : jacobiSym v f=1 := by
  let w := 4*v-1
  have E : w+1=4*v := by dsimp [w]; omega
  obtain ⟨k,hk⟩ := dv
  have th : f%4=3 := by
    have := show f+1=4*(v*k) by rw [hk]; ring
    omega
  have F : Odd f := Nat.odd_iff.mpr (by omega)
  have W : Odd w := Nat.odd_iff.mpr (by omega)
  have eq : f ≡ w [MOD 4*v] := by
    apply Nat.ModEq.add_right_cancel' 1
    exact (Nat.modEq_zero_iff_dvd.mpr ⟨k,hk⟩).trans
      (Nat.modEq_zero_iff_dvd.mpr (show 4*v ∣ w+1 by rw [E])).symm
  have char : jacobiSym v f=jacobiSym v w := by
    calc
      _ = jacobiSym v (f%(4*v)) := jacobiSym.mod_right' v F
      _ = jacobiSym v (w%(4*v)) := by rw [show f%(4*v)=w%(4*v) from eq]
      _ = _ := (jacobiSym.mod_right' v W).symm
  rw [char]
  have u : (4:ℤ)*v ≡ 1 [ZMOD w] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    have z : (w:ℤ)+1=4*v := by exact_mod_cast E
    linarith
  have j := jacobiSym.mod_left' u
  have co : (2:ℤ).gcd w=1 := Nat.coprime_two_left.mpr W
  have j4 : jacobiSym 4 w=1 := by simpa using jacobiSym.sq_one' co
  simpa only [jacobiSym.mul_left,j4,one_mul,jacobiSym.one_left] using j

/-- Type II, using fC=NA+B. The negative reduced ratio -B/C is -f
modulo N whenever C is a unit. -/
theorem typeII (N A B C D f : ℕ) (odd : Odd N) (ap : 0<A) (bp : 0<B)
    (hf : f+1=4*D*A*B) (eq : f*C=N*A+B) : jacobiSym (-(f:ℤ)) N= -1 := by
  have three : f%4=3 := by
    have := show f+1=4*(D*A*B) by rw [hf]; ring
    omega
  have fo : Odd f := Nat.odd_iff.mpr (by omega)
  have pos := Nat.mul_pos ap bp
  have U := unit_sign (A*B) f pos ⟨D,by rw [hf]; ring⟩
  rw [Nat.cast_mul,jacobiSym.mul_left] at U
  have m : (N:ℤ)*A ≡ -(B:ℤ) [ZMOD f] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(C:ℤ),?_⟩
    have z : (f:ℤ)*C=N*A+B := by exact_mod_cast eq
    linarith
  have J := jacobiSym.mod_left' m
  rw [jacobiSym.mul_left,jacobiSym.neg _ fo,ZMod.χ₄_nat_three_mod_four three] at J
  rw [swap _ _ odd three]
  rcases jacobiSym.trichotomy (A:ℤ) f with h|h|h <;> rw [h] at U J <;> nlinarith only [U,J]

/-- Type I, using f=NF and F | a+b. This returns the sign of -b/a
when a is a unit modulo N. -/
theorem typeI (N a b m F k : ℕ) (odd : Odd N) (ap : 0<a) (bp : 0<b)
    (fac : N*F+1=4*m*a*b) (sum : F*k=a+b) (co : a.Coprime F) :
    jacobiSym (-((a:ℤ)*b)) N= -1 := by
  have three : (N*F)%4=3 := by
    have := show N*F+1=4*(m*a*b) by rw [fac]; ring
    omega
  have no := Nat.odd_iff.mp odd
  have ofac : Odd (N*F) := Nat.odd_iff.mpr (by omega)
  have fo : Odd F := by
    have u := Nat.odd_iff.mp ofac
    rw [Nat.mul_mod,no] at u
    exact Nat.odd_iff.mpr (by simpa using u)
  have U := unit_sign (a*b) (N*F) (Nat.mul_pos ap bp) ⟨m,by rw [fac]; ring⟩
  have Fpos := Odd.pos fo
  have Npos := Odd.pos odd
  have H := jacobiSym.mul_right' ((a:ℤ)*b) Npos.ne' Fpos.ne'
  rw [Nat.cast_mul,H] at U
  have mF : (a:ℤ)*b ≡ -(a:ℤ)^2 [ZMOD F] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((a:ℤ)*k),?_⟩
    have z : (F:ℤ)*k=a+b := by exact_mod_cast sum
    nlinarith only [congrArg ((a:ℤ)*·) z]
  have V := jacobiSym.mod_left' mF
  rw [jacobiSym.neg _ fo,jacobiSym.sq_one' (show (a:ℤ).gcd F=1 from co),mul_one] at V
  have P := jacobiSym.mul_right' (-1) Npos.ne' Fpos.ne'
  rw [jacobiSym.at_neg_one ofac,ZMod.χ₄_nat_three_mod_four three,jacobiSym.at_neg_one odd,
    jacobiSym.at_neg_one fo] at P
  rw [V] at U
  rw [jacobiSym.neg _ odd]
  rcases (show F%4=1 ∨ F%4=3 by have := Nat.odd_iff.mp fo; omega) with f1|f3
  · rw [ZMod.χ₄_nat_one_mod_four f1] at *
    simp at U P
    rw [U]
    simpa using P.symm
  · rw [ZMod.χ₄_nat_three_mod_four f3] at *
    have u : jacobiSym ((a:ℤ)*b) N= -1 := by linarith only [U]
    rw [u]
    exact P.symm

#print axioms typeI
#print axioms typeII
end ErdosStrausOrdered.RatioSign
