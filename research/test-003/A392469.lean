import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
OEIS A392469, partial result for the strict record predicate used by Left to Solve.
In that predicate the first record is (7,2). Every integer p = 7t+3 admits
multiplier 2, using x = 2t+1 and z = 2px. Thus no such p above 7 sets
a strict record. In particular 73, the first prime listed by OEIS, is
excluded by the formal predicate. The unrestricted logarithmic bound is open here.
-/

namespace OMA.S_oeis_a392469

def HasDecomposition (p k : ℕ) : Prop :=
  0 < k ∧ ∃ x z : ℕ, 0 < x ∧ 0 < z ∧
    (4 : ℚ) / p = 1 / x + 1 / ((k : ℚ) * p) + 1 / z

def IsRecord (p k : ℕ) : Prop :=
  p.Prime ∧ 2 ≤ k ∧ HasDecomposition p k ∧
    (∀ j < k, ¬ HasDecomposition p j) ∧
    ∀ q < p, q.Prime → ∃ j < k, HasDecomposition q j

private theorem seven_aux (x z : ℕ) (hx : 0 < x) (h : x ≤ z)
    (e : 3*x*z = 7*(x+z)) : False := by
  by_cases hb : x ≤ 4
  · interval_cases x <;> omega
  · have u : 5*z ≤ x*z := Nat.mul_le_mul_right z (by omega)
    have v : x*5 ≤ x*z := Nat.mul_le_mul_left x (by omega : 5 ≤ z)
    nlinarith

theorem seven_no_one : ¬ HasDecomposition 7 1 := by
  rintro ⟨_, x, z, hx, hz, eqn⟩
  have eq' : (3:ℚ)*x*z = 7*(x+z) := by
    push_cast at eqn
    field_simp at eqn
    nlinarith
  have e : 3*x*z = 7*(x+z) := by exact_mod_cast eq'
  rcases le_total x z with h | h
  · exact seven_aux x z hx h e
  · exact seven_aux z x hz h (by nlinarith [e])

theorem seven_record : IsRecord 7 2 := by
  refine ⟨by decide, by decide, ⟨by decide, 3, 6, by decide, by decide, by norm_num⟩, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact fun h => (by omega : ¬ 0 < 0) h.1
    · exact seven_no_one
  · intro q hq hp
    interval_cases q <;> try (exfalso; revert hp; decide)
    all_goals refine ⟨1, by decide, by decide, ?_⟩
    · exact ⟨1, 2, by decide, by decide, by norm_num⟩
    · exact ⟨2, 2, by decide, by decide, by norm_num⟩
    · exact ⟨2, 10, by decide, by decide, by norm_num⟩

theorem two_for_three_mod_seven (p : ℕ) (h : p % 7 = 3) : HasDecomposition p 2 := by
  let x := 2*(p/7)+1
  have hx : 0 < x := by dsimp [x]; omega
  have hp : 0 < p := by omega
  have e : 7*x = 2*p+1 := by dsimp [x]; omega
  have er : (7:ℚ)*x = 2*p+1 := by exact_mod_cast e
  refine ⟨by decide, x, 2*p*x, hx, by positivity, ?_⟩
  push_cast
  field_simp
  nlinarith

theorem no_later_record_three_mod_seven (p k : ℕ) (hp : 7 < p) (h : p % 7 = 3) :
    ¬ IsRecord p k := by
  rintro ⟨_, hk, _, least, prev⟩
  have bound : k ≤ 2 := by
    by_contra! hh
    exact least 2 hh (two_for_three_mod_seven p h)
  obtain ⟨j, hj, hjd⟩ := prev 7 hp (by decide)
  have : j = 1 := by have := hjd.1; omega
  exact seven_no_one (this ▸ hjd)

theorem seventy_three_no_record (k : ℕ) : ¬ IsRecord 73 k :=
  no_later_record_three_mod_seven 73 k (by decide) (by decide)

theorem record_bound_on_family (p k : ℕ) (family : p = 7 ∨ p % 7 = 3)
    (record : IsRecord p k) : (k : ℝ) ≤ (2 / Real.log 7) * Real.log p := by
  obtain ⟨prime, hk, dec, least, prev⟩ := record
  have lower : 7 ≤ p := by
    by_contra! h
    obtain ⟨j, hj, hd⟩ := seven_record.2.2.2.2 p h prime
    exact least j (by omega) hd
  have eq7 : p = 7 := by
    rcases family with h | h
    · exact h
    · by_contra ne
      exact no_later_record_three_mod_seven p k (by omega) h ⟨prime, hk, dec, least, prev⟩
  subst p
  have upper : k ≤ 2 := by
    by_contra! h
    exact least 2 h seven_record.2.2.1
  have pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
  change (k : ℝ) ≤ 2 / Real.log 7 * Real.log 7
  rw [div_mul_cancel₀ _ pos.ne']
  exact_mod_cast upper

#print axioms record_bound_on_family
#print axioms seven_record
#print axioms two_for_three_mod_seven
#print axioms no_later_record_three_mod_seven
#print axioms seventy_three_no_record

end OMA.S_oeis_a392469
