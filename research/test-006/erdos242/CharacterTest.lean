import Nonresidue
import TwoTargets
import CertificateCore
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace ErdosStrausOrdered

private theorem positive_product (s a : ℕ) (ap : 0<a)
    (all : ∀ q, q.Prime → q ∣ a → jacobiSym q s=1) : jacobiSym a s=1 := by
  induction a using induction_on_primes with
  | zero => omega
  | one => exact jacobiSym.one_left _
  | prime_mul p a hp ih =>
    rw [Nat.cast_mul,jacobiSym.mul_left,all p hp (dvd_mul_right ..),one_mul]
    exact ih (by by_contra! h; simp [show a=0 by omega] at ap)
      (fun q h d => all q h (d.trans (dvd_mul_left ..)))

/-- Every solution in the indicated range needs an actual prime quadratic
nonresidue modulo p dividing its first denominator. -/
theorem necessary_nonresidue (p x y z s : ℕ) (hp : p.Prime) (pr : p%8=1)
    (sn : s<p) (shift : 4*x=p+s) (sol : Sol p x y z) :
    ∃ q, q.Prime ∧ q ∣ x ∧ jacobiSym q p = -1 := by
  have sr : s%4=3 := by omega
  have os : Odd s := Nat.odd_iff.mpr (by omega)
  have xp := sol.1
  have xlt : x<p := by omega
  by_contra! bad
  have all (q : ℕ) (hq : q.Prime) (d : q ∣ x) : jacobiSym q s=1 := by
    have qlt := Nat.le_of_dvd xp d
    have cp := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos (by omega : q<p))).symm
    rw [shift_character p s x q pr shift hq d]
    exact (jacobiSym.eq_one_or_neg_one (by simpa [Nat.Coprime] using cp)).resolve_right (bad q hq d)
  obtain ⟨d,hd,h⟩ := (two_targets p x s hp (by omega) sn shift).1 ⟨y,z,sol⟩
  have dp := Nat.pos_of_dvd_of_pos hd (pow_pos xp 2)
  have jd := positive_product s d dp (fun q hq dv => all q hq (hq.dvd_of_dvd_pow (dv.trans hd)))
  have jx := positive_product s x xp all
  rcases h with h|h
  · have eq : (d:ℤ) ≡ -(x:ℤ) [ZMOD s] := by
      obtain ⟨k,hk⟩ := h
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(k:ℤ),?_⟩
      have h' : (x:ℤ)+d=s*k := by exact_mod_cast hk
      linarith
    have e := jacobiSym.mod_left' eq
    rw [jd,jacobiSym.neg _ os,ZMod.χ₄_nat_three_mod_four sr,jx] at e
    omega
  · have eq : (4:ℤ)*d ≡ -1 [ZMOD s] := by
      obtain ⟨k,hk⟩ := h
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(k:ℤ),?_⟩
      have h' : 1+4*(d:ℤ)=s*k := by exact_mod_cast hk
      linarith
    have e := jacobiSym.mod_left' eq
    have cop : (2:ℤ).gcd s=1 := by change Nat.gcd 2 s=1; exact Nat.coprime_two_left.mpr os
    have j4 : jacobiSym 4 s=1 := by simpa using jacobiSym.sq_one' cop
    rw [jacobiSym.mul_left,j4,jd,jacobiSym.at_neg_one os,ZMod.χ₄_nat_three_mod_four sr] at e
    omega

/-- For a prime offset the negative character becomes sufficient when x
contains enough copies of the given prime factor (Euler's criterion). -/
theorem prime_shift_power (p x q s : ℕ) (hp : p.Prime) (hs : s.Prime) (big : 2<s)
    (sn : s<p) (shift : 4*x=p+s) (neg : jacobiSym q s = -1)
    (div : q^(s/2) ∣ x) : ∃ y z, Sol p x y z := by
  let : Fact s.Prime := ⟨hs⟩
  have eq := legendreSym.eq_pow s (q:ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym,neg] at eq
  push_cast at eq
  apply (two_targets p x s hp big sn shift).2
  refine ⟨x*q^(s/2),by simpa [pow_two] using Nat.mul_dvd_mul_left x div,Or.inl ?_⟩
  apply (ZMod.natCast_eq_zero_iff ..).1
  push_cast
  linear_combination -(x:ZMod s)*eq

/-- The nearest multiple of the least nonresidue can fail even at a
prime shift. The same p has a strict solution at a different shift. -/
theorem nearest_failure :
    Nat.Prime 16921 ∧ Nat.Prime 31 ∧ Nat.Prime 13 ∧ 4*4238=16921+31 ∧
    4238=13*(16921/(4*13)+1) ∧ jacobiSym 13 31 = -1 ∧
    (∀ a : ℕ, 0<a → a<13 → jacobiSym a 16921=1) ∧
    (¬ ∃ y z, Sol 16921 4238 y z) ∧ (∃ y z, Sol 16921 4234 y z) := by
  have hp : Nat.Prime 16921 := by norm_num
  refine ⟨hp,by norm_num,by norm_num,rfl,rfl,by norm_num,?_,?_,?_⟩
  · intro a ha hb
    interval_cases a <;> norm_num
  · rintro ⟨y,z,h⟩
    exact Certificates.rejects_sound 16921 4238 [2,13,163] [2,13,163] hp
      (by simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]; norm_num)
      (by decide) y z (by have := h.1; have := h.2.1; omega)
      (by have := h.2.2.1; have := h.2.1; omega) h.2.2.2
  · exact (two_targets 16921 4234 15 hp (by decide) (by decide) rfl).2
      ⟨116,by decide,Or.inl (by decide)⟩

#print axioms necessary_nonresidue
#print axioms prime_shift_power
#print axioms nearest_failure
end ErdosStrausOrdered
