import Nonresidue
import Mathlib.Tactic.Primality

namespace ErdosStrausOrdered.NormObstructions

private theorem transfer (N f x r : ℕ) (pr : N%8=1) (sh : 4*x=N+f)
    (rp : 0<r) (dv : r ∣ x^2) : jacobiSym r f=jacobiSym r N := by
  induction r using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul q n hq ih =>
    rw [Nat.cast_mul,jacobiSym.mul_left,jacobiSym.mul_left,
      shift_character N f x q pr sh hq (hq.dvd_of_dvd_pow ((dvd_mul_right ..).trans dv)),
      ih (by by_contra! h; simp [show n=0 by omega] at rp) ((dvd_mul_left ..).trans dv)]

/-- A coprime positive excess has negative Jacobi symbol even at a
composite input. The equations are the standard cleared factor equations. -/
theorem coprime_defect (N f x y r e : ℕ) (pr : N%8=1) (sh : 4*x=N+f)
    (dy : f*y=N*x+r) (prod : r*e=(N*x)^2) (rp : 0<r) (unit : r.Coprime N) :
    jacobiSym r N= -1 := by
  have dv : r ∣ x^2 := by
    exact (unit.pow_right 2).dvd_of_dvd_mul_left (show r ∣ N^2*x^2 from
      mul_pow N x 2 ▸ ⟨e,prod.symm⟩)
  rw [←transfer N f x r pr sh rp dv]
  let g := x.gcd f
  have gx : g ∣ x := Nat.gcd_dvd_left .. 
  have gf : g ∣ f := Nat.gcd_dvd_right ..
  have gn : g ∣ N := by
    have d := dvd_mul_of_dvd_right gx 4
    rw [sh,Nat.dvd_add_left gf] at d
    exact d
  have gr : g ∣ r := by
    have d := dvd_mul_of_dvd_left gf y
    have dn := dvd_mul_of_dvd_right gx N
    rw [dy,Nat.dvd_add_right dn] at d
    exact d
  have cp : x.Coprime f := by
    exact Nat.eq_one_of_dvd_one (unit ▸ Nat.dvd_gcd gr gn : g ∣ 1)
  have of' : Odd f := Nat.odd_iff.mpr (by omega)
  have cop := (Nat.coprime_two_left.mpr of').mul_left cp
  have mod : (r:ℤ) ≡ -(2*(x:ℤ))^2 [ZMOD f] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((y:ℤ)+x),?_⟩
    have u : (4:ℤ)*x=N+f := by exact_mod_cast sh
    have v : (f:ℤ)*y=N*x+r := by exact_mod_cast dy
    nlinarith only [v,congrArg (·*(x:ℤ)) u]
  rw [jacobiSym.mod_left' mod,jacobiSym.neg _ of',
    ZMod.χ₄_nat_three_mod_four (by omega : f%4=3),
    jacobiSym.sq_one' (by exact_mod_cast cop : (2*(x:ℤ)).gcd f=1)]
  norm_num

theorem norm_inputs (u v a : ℤ) :
    (1+3*(2*u)^2)+(4*v^2-1)=4*(v^2+3*u^2) ∧
    (12*v^2-1)*(1+3*(2*u)^2)+1=4*3*(v^2+(12*v^2-1)*u^2) ∧
    4*(a*(a+1))*(1+3*(2*u)^2)+1=(2*a+1)^2+3*(a*(a+1))*(4*u)^2 := by
  constructor
  · ring
  constructor <;> ring

theorem sample_prime : Nat.Prime 221360928884514619393 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2,3] }])

theorem sample_solution : Sol 221360928884514619393 55340232221128654850
    1837524781373067702779699205241128458650
    36750495627461354054431839228178867421185 := by
  norm_num [Sol]

#print axioms sample_prime
#print axioms sample_solution
#print axioms coprime_defect
#print axioms norm_inputs
end ErdosStrausOrdered.NormObstructions
