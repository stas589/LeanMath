import Mathlib

/-! A144637, Peter Bala's integrality and parity conjectures (19 February 2026).
The hypotheses in the last theorem are the defining reversion and column-2
identity used by the public formal statement. The conclusion concerns all
coefficients of A(6x)/18. -/
namespace Bala144637
open PowerSeries
noncomputable section

private def step {R : Type*} [CommRing R] (y : R⟦X⟧) : R⟦X⟧ :=
  X^2 - 6*X*y - 3*y^2 - 36*y^3

private def approx : ℕ → ℤ⟦X⟧
  | 0 => 0
  | n+1 => step (approx n)

private theorem step_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (y : R⟦X⟧) :
    map f (step y) = step (map f y) := by simp [step,map_ofNat]

private theorem approx_zero (d : ℕ) : constantCoeff (approx d) = 0 := by
  induction d with
  | zero => simp [approx]
  | succ d ih => simp [approx,step,ih]

private theorem precision (y : ℚ⟦X⟧) (c : constantCoeff y = 0) (fix : y = step y) (d : ℕ) :
    (X : ℚ⟦X⟧)^d ∣ y - map (Int.castRingHom ℚ) (approx d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let v := map (Int.castRingHom ℚ) (approx d)
    have cv : constantCoeff v = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      change coeff 0 (map (Int.castRingHom ℚ) (approx d)) = 0
      rw [coeff_map, coeff_zero_eq_constantCoeff_apply,approx_zero,map_zero]
    let h := -(6*X + 3*(y+v) + 36*(y^2+y*v+v^2))
    have div : X ∣ h := X_dvd_iff.mpr (by simp [h,c,cv])
    have e : y - map (Int.castRingHom ℚ) (approx (d+1)) = (y-v)*h := by
      change y - map _ (step _) = _
      rw [step_map]
      change y - step v = _
      conv_lhs => lhs; rw [fix]
      unfold step h
      ring
    rw [e,pow_succ]
    exact mul_dvd_mul ih div

private theorem mod_shape (d : ℕ) :
    map (Int.castRingHom (ZMod 2)) (approx d) =
      ∑ i ∈ Finset.range d, (X : (ZMod 2)⟦X⟧)^(2^(i+1)) := by
  induction d with
  | zero => simp [approx]
  | succ d ih =>
    rw [approx,step_map,ih]
    let s := ∑ i ∈ Finset.range d, (X : (ZMod 2)⟦X⟧)^(2^(i+1))
    have hs : s^2 = ∑ i ∈ Finset.range d, (X : (ZMod 2)⟦X⟧)^(2^(i+1+1)) := by
      change (∑ i ∈ Finset.range d, (X : (ZMod 2)⟦X⟧)^(2^(i+1)))^2 = _
      letI : ExpChar ((ZMod 2)⟦X⟧) 2 := expChar_of_injective_ringHom (C (R := ZMod 2)).injective 2
      rw [sum_pow_char]
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_mul, pow_succ 2 (i+1)]
    rw [Finset.sum_range_succ']
    change step s = _ + _
    have c6 : (6 : (ZMod 2)⟦X⟧) = 0 := by
      simpa only [map_ofNat,map_neg,map_one,map_zero] using congrArg (C (R := ZMod 2)) (by decide : (6 : ZMod 2) = 0)
    have c3 : (3 : (ZMod 2)⟦X⟧) = -1 := by
      simpa only [map_ofNat,map_neg,map_one,map_zero] using congrArg (C (R := ZMod 2)) (by decide : (3 : ZMod 2) = -1)
    have c36 : (36 : (ZMod 2)⟦X⟧) = 0 := by
      simpa only [map_ofNat,map_neg,map_one,map_zero] using congrArg (C (R := ZMod 2)) (by decide : (36 : ZMod 2) = 0)
    simp [step,c6,c3,c36,hs,add_comm]

private theorem mod_coeff (n : ℕ) :
    ((coeff n (approx (n+1)) : ℤ) : ZMod 2) = 1 ↔ ∃ k : ℕ, n=2^(k+1) := by
  rw [← show (Int.castRingHom (ZMod 2)) (coeff n (approx (n+1))) =
      ((coeff n (approx (n+1)) : ℤ) : ZMod 2) from rfl, ← coeff_map, mod_shape]
  simp only [map_sum,coeff_X_pow]
  constructor
  · intro h
    by_contra! hno
    simp [hno] at h
  · rintro ⟨k,h⟩
    rw [Finset.sum_eq_single k]
    · simp [h]
    · intro j _ ne
      have inj := ((pow_right_strictMono₀ (by decide : (1:ℕ)<2)).injective)
      simp [h,show 2^(k+1) ≠ (2:ℕ)^(j+1) from fun he => ne (by have := inj he; omega)]
    · intro hn
      have hk := (k+1).lt_two_pow_self
      simp only [Finset.mem_range,not_lt] at hn
      omega

/-- An integral witness for each normalized coefficient, odd exactly at
indices 2,4,8,..., from the defining series B and A of OEIS A144637. -/
theorem bala {B A : ℚ⟦X⟧} (b0 : constantCoeff B = 0)
    (b : B^3 + 3*B^2 + 6*B = 6*X) (a : 2*A = B^2) (n : ℕ) :
    ∃ z : ℤ, (z : ℚ) = 6^n * coeff n A / 18 ∧ (Odd z ↔ ∃ k : ℕ, n = 2^(k+1)) := by
  let U := rescale (6:ℚ) B
  let V := rescale (6:ℚ) A
  let y := C (1/18:ℚ)*V
  have b' := congrArg (rescale (6:ℚ)) b
  have a' := congrArg (rescale (6:ℚ)) a
  simp only [map_add,map_mul,map_pow,map_ofNat,rescale_X] at b' a'
  change U^3 + 3*U^2 + 6*U = 6*(6*X) at b'
  change 2*V = U^2 at a'
  have u0 : constantCoeff U = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change coeff 0 (rescale (6:ℚ) B) = 0
    simp [b0, coeff_zero_eq_constantCoeff_apply]
  have v0 := congrArg constantCoeff a'
  simp [u0,map_ofNat] at v0
  have y0 : constantCoeff y = 0 := by simp [y,v0]
  have vy : (18:ℚ⟦X⟧)*y = V := by
    have one : (18:ℚ⟦X⟧)*C (1/18:ℚ) = 1 := by
      rw [← map_ofNat (C (R := ℚ)) 18, ← map_mul]; norm_num
    calc 18*y = (18*C (1/18:ℚ))*V := by dsimp [y]; ring
         _ = V := by rw [one,one_mul]
  have b2 : U*(U^2+6) = 36*X-3*U^2 := by linear_combination b'
  have sq := congrArg (fun t : ℚ⟦X⟧ => t^2) b2
  change (U*(U^2+6))^2 = (36*X-3*U^2)^2 at sq
  rw [mul_pow,← a',← vy] at sq
  have fix : y = step y := by
    unfold step
    apply mul_left_cancel₀ (show (1296:ℚ⟦X⟧) ≠ 0 by
      intro he
      have bad := congrArg (constantCoeff (R := ℚ)) he
      norm_num [map_ofNat] at bad)
    linear_combination sq
  refine ⟨coeff n (approx (n+1)), ?_, ZMod.intCast_eq_one_iff_odd.symm.trans (mod_coeff n)⟩
  have h := X_pow_dvd_iff.mp (precision y y0 fix (n+1)) n (by omega)
  simp only [map_sub,coeff_map,Int.coe_castRingHom,sub_eq_zero] at h
  rw [← h]
  simp [y,V,coeff_C_mul,div_eq_mul_inv,mul_comm]

#print axioms bala
end
end Bala144637
