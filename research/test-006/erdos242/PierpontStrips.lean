import OrderedFactors
import Mathlib.Tactic

namespace ErdosStrausOrdered.PierpontStrips

/-- Two consecutive equal residues certify an entire geometric progression,
including nonunits at composite moduli. -/
theorem ray {M C B : ℕ} (h : C*B ≡ C [MOD M]) (k : ℕ) :
    1+C*B^k ≡ 1+C [MOD M] := by
  apply Nat.ModEq.add_left
  induction k with
  | zero => simp only [pow_zero,mul_one]; rfl
  | succ k ih =>
    rw [pow_succ,← mul_assoc]
    exact (ih.mul_right B).trans h

/-- If the candidate denominator is fixed modulo f, this certifies d|m²
for every lift even when d itself does not divide the period. -/
theorem square_divisor {m f d : ℕ} (a : f ∣ m) (b : d ∣ f^2) : d ∣ m^2 := by
  obtain ⟨k,rfl⟩ := a
  exact b.trans (by rw [mul_pow]; exact dvd_mul_right _ _)

/-- Pairing divisors of m² gives the two integral quotients used at either
endpoint. If s>2 and d is a unit modulo s, the quotients are distinct. -/
theorem paired {s m d e : ℕ} (hs : 2<s) (unit : Nat.Coprime s d)
    (hit : s ∣ m+d) (pair : d*e=m^2) :
    s ∣ m+e ∧ d≠e := by
  have sm : d*m+d*e ≡ 0 [MOD s] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr hit).mul_left m
    rw [mul_add,mul_zero] at h
    simpa [pow_two, pair, Nat.mul_comm, Nat.add_comm] using h
  have other : s ∣ m+e := unit.dvd_of_dvd_mul_left
    (by simpa [mul_add] using Nat.modEq_zero_iff_dvd.mp sm)
  refine ⟨other,?_⟩
  rintro rfl
  have eq : d=m := by nlinarith
  have two : s ∣ 2 := unit.dvd_of_dvd_mul_right (by simpa [eq,two_mul] using hit)
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hs) two

private theorem two_units (s m d e y z : ℕ) (sm : 0<s) (mp : 0<m)
    (hy : s*y=m+d) (hz : s*z=m+e) (prod : d*e=m^2) :
    (s:ℚ)/m = 1/y + 1/z := by
  have yp : 0<y := by by_contra! h; simp [show y=0 by omega] at hy; omega
  have zp : 0<z := by by_contra! h; simp [show z=0 by omega] at hz; omega
  have eq : s*y*z=m*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left sm
    nlinarith only [congrArg (fun w : ℕ => w*(m+e)) hy,
      congrArg (fun w : ℕ => w*(s*y)) hz,congrArg (fun w : ℕ => w*m) hy,
      congrArg (fun w : ℕ => w*m) hz,prod]
  have eq' : (s:ℚ)*y*z=m*(y+z) := by exact_mod_cast eq
  field_simp
  nlinarith

/-- Last-denominator construction, strictly ordered even at composite N. -/
theorem last_pair (N s m d e : ℕ) (hs : 2<s) (mp : 0<m)
    (shift : 4*m=s*N+1) (pair : d*e=m^2) (de : d<e)
    (hd : s ∣ m+d) (he : s ∣ m+e) (large : 2≤m) :
    ∃ x y, Sol N x y (N*m) := by
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := he
  have xp : 0<x := by by_contra! h; simp [show x=0 by omega] at hx; omega
  have xy : x<y := by
    by_contra! h
    have := Nat.mul_le_mul_left s h
    omega
  have dp : 0<d := by
    by_contra! h
    have pos := pow_pos mp 2
    simp [show d=0 by omega] at pair
    omega
  have eb : e≤m^2 := by rw [←pair]; simpa using Nat.mul_le_mul_right e dp
  have yz : y<N*m := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left s h
    have h₂ := Nat.mul_lt_mul_of_pos_right (show m+1<s*N by omega) mp
    nlinarith only [h₁,h₂,eb,hy]
  have two := two_units s m d e x y (by omega) mp hx.symm hy.symm pair
  have eq : 4*(m:ℚ) = s*N+1 := by exact_mod_cast shift
  have np : 0<N := by by_contra! h; simp [show N=0 by omega] at shift
  refine ⟨x,y,xp,xy,yz,?_⟩
  rw [←two]
  push_cast
  field_simp
  nlinarith

#print axioms last_pair
#print axioms ray
#print axioms square_divisor
#print axioms paired
end ErdosStrausOrdered.PierpontStrips
