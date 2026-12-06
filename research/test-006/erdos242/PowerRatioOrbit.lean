import Mathlib

namespace ErdosStrausOrdered.PowerRatioOrbit

/-- A proper positive divisor of b+1 is at most half of b+1. -/
private theorem half (b d : ℕ) (hd : d ∣ b+1) (hne : d ≠ b+1) :
    2*d ≤ b+1 := by
  obtain ⟨v,hv⟩ := hd
  have two : 2≤v := by
    by_contra! h
    interval_cases v <;> simp_all
  simpa [hv, Nat.mul_comm] using Nat.mul_le_mul_left d two

/-- A divisor of b+1 cannot represent a small negative residue modulo b. -/
theorem exclude_negative (b n d : ℕ) (np : 1<n) (big : 2*n+1<b)
    (div : d ∣ b+1) : ¬ b ∣ n+d := by
  intro h
  have ub := Nat.le_of_dvd (show 0<b+1 by omega) div
  have r : n+d=b := by
    obtain ⟨v,hv⟩ := h
    by_cases one : v≤1
    · interval_cases v <;> simp_all
    · have low := Nat.mul_le_mul_left b (show 2≤v by omega)
      omega
  have hd := half b d div (by omega)
  omega

/-- In the opposite half-orbit the complementary divisor has to equal n. -/
theorem exclude_positive (b n d p : ℕ) (np : 1<n) (nb : n<b)
    (div : d ∣ b+1) (pn : p ∣ n) (unit : ¬p ∣ b+1) :
    ¬ d ≡ n [MOD b] := by
  intro h
  have ub := Nat.le_of_dvd (show 0<b+1 by omega) div
  by_cases small : d<b
  · have eq : d=n := by simpa [Nat.ModEq,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt nb] using h
    exact unit (pn.trans (eq ▸ div))
  · have e : d=b ∨ d=b+1 := by omega
    rcases e with e | e
    · rw [e] at h
      simp [Nat.ModEq,Nat.mod_eq_of_lt nb] at h
      omega
    · rw [e] at h
      simp [Nat.ModEq,Nat.mod_eq_of_lt nb,Nat.mod_eq_of_lt (show 1<b by omega)] at h
      omega

/-- The gap extends from the base to just below the prescribed exponent. -/
theorem first_hit (p b j k d : ℕ) (pp : 1<p) (jp : 0<j) (jk : j<k)
    (wide : 2*p^(k/2)+1<b) (unit : ¬p ∣ b+1)
    (anchor : (p : ZMod b)^k = -1) (div : d ∣ b+1) :
    (p : ZMod b)^j ≠ -(d : ZMod b) := by
  intro hit
  by_cases low : j≤k/2
  · have size := Nat.pow_le_pow_right (by omega : 0<p) low
    have pos := Nat.one_lt_pow (by omega : j≠0) pp
    apply exclude_negative b (p^j) d pos (by omega) div
    apply (ZMod.natCast_eq_zero_iff ..).1
    push_cast
    rw [hit]
    ring
  · let e := k-j
    have ep : 0<e := by dsimp [e]; omega
    have ej : j+e=k := by dsimp [e]; omega
    have small : e≤k/2 := by dsimp [e]; omega
    obtain ⟨v,hv⟩ := div
    have inv : (d : ZMod b)*v=1 := by
      simpa using (congrArg (Nat.cast : ℕ → ZMod b) hv).symm
    have pw : (p : ZMod b)^j * (p : ZMod b)^e = -1 := by
      rw [←pow_add,ej,anchor]
    rw [hit] at pw
    have same : (v : ZMod b)=(p : ZMod b)^e := by
      linear_combination (v : ZMod b)*pw + (p : ZMod b)^e*inv
    have bound := Nat.pow_le_pow_right (by omega : 0<p) small
    have pos := Nat.one_lt_pow (by omega : e≠0) pp
    apply exclude_positive b (p^e) v p pos (by omega) (Dvd.intro_left d hv.symm)
      (dvd_pow_self _ (by omega)) unit
    apply (ZMod.natCast_eq_natCast_iff ..).1
    simpa using same

#print axioms first_hit
end ErdosStrausOrdered.PowerRatioOrbit
