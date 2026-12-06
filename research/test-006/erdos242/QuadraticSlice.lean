import PrimeRange
import RatioSign

namespace ErdosStrausOrdered.QuadraticSlice

/-- All asymmetric factor pairs in the quadratic family have constant excess. -/
theorem moving_product (t c u l : ℚ) (unit : l≠0) :
    let P := t^2+c
    let A := (P+l*(P+2*u*t+2*u^2))/4
    let B := (P+(P-2*u*t+2*u^2)/l)/4
    4*A*B-P*(A+B)=u^2*(c+u^2) := by
  dsimp
  field_simp
  ring

/-- A fixed excess in an integral primitive type I row is a nonresidue. -/
theorem excess_sign (N a b m F k g r : ℕ) (one : N%4=1) (ap : 0<a) (bp : 0<b)
    (fac : N*F+1=4*m*a*b) (sum : F*k=a+b) (co : a.Coprime F)
    (units : (2*g).Coprime N) (excess : r+N*g*(a+b)=4*g^2*a*b) :
    jacobiSym (r:ℤ) N = -1 := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have neg := RatioSign.typeI N a b m F k odd ap bp fac sum co
  rw [jacobiSym.neg _ odd,ZMod.χ₄_nat_one_mod_four one,one_mul] at neg
  have mod : (r:ℤ) ≡ ((2*g:ℕ):ℤ)^2*(a*b) [ZMOD N] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(g:ℤ)*(a+b),?_⟩
    have e : (r:ℤ)+N*g*(a+b)=4*(g:ℤ)^2*a*b := by exact_mod_cast excess
    push_cast
    linarith only [e]
  rw [jacobiSym.mod_left' mod,jacobiSym.mul_left,jacobiSym.sq_one'
    (show ((2*g:ℕ):ℤ).gcd N=1 from units),one_mul]
  exact neg

/-- A strict moving family on t = 520j+8 for P=t²+9. -/
theorem slice_nine (j : ℕ) :
    let n := (520*j+8)^2+9
    let a := 7280*j^2+226*j+2
    let b := 946400*j^2+25740*j+210
    Sol n (10*a) b (n*a*b) := by
  dsimp
  refine ⟨by positivity,by nlinarith [Nat.zero_le (j^2)],?_,?_⟩
  · have large : 1<((520*j+8)^2+9)*(7280*j^2+226*j+2) := by
      nlinarith [Nat.zero_le (j^2),Nat.zero_le (j^3),Nat.zero_le (j^4)]
    simpa using Nat.mul_lt_mul_of_pos_right large
      (show 0<946400*j^2+25740*j+210 by positivity)
  · push_cast
    field_simp
    ring

#print axioms moving_product
#print axioms excess_sign
#print axioms slice_nine
end ErdosStrausOrdered.QuadraticSlice
