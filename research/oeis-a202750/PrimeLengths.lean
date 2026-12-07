import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! A prime-length reduction for the twelve integer means of OEIS A202750.
The input x may be negative. Division by p is never used in the coefficient ring. -/
namespace Sun202750
open Finset

def row {R : Type*} [CommRing R] (x : R) (k : ℕ) : R :=
  ∑ j ∈ range (k+1), (k.choose j : R)^4 * x^j

def total {R : Type*} [CommRing R] (x A B : R) (n : ℕ) : R :=
  ∑ k ∈ range n, (A*(k:R)+B)*row x k

private theorem blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p m : ℕ) :
    ∑ i ∈ range (m*p), f i = ∑ a ∈ range m, ∑ b ∈ range p, f (a*p+b) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem pad {R : Type*} [CommRing R] (x : R) (k N : ℕ) (h : k < N) :
    row x k = ∑ j ∈ range N, (k.choose j : R)^4*x^j := by
  apply sum_subset (range_mono (by omega))
  intro j hj hj'
  have := Nat.choose_eq_zero_of_lt (n := k) (k := j) (by simp at hj'; omega)
  simp [this]

variable {p : ℕ} [Fact p.Prime]

theorem row_digits (x : ZMod p) (a b : ℕ) (hb : b < p) :
    row x (a*p+b) = row x a * row x b := by
  have hp := (Fact.out : p.Prime).pos
  rw [pad x (a*p+b) ((a+1)*p) (by rw [Nat.add_mul]; omega), blocks]
  unfold row
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  change _ = _ * row x b
  rw [pad x b p hb, mul_sum]
  apply sum_congr rfl
  intro j hj
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := a*p+b) (k := i*p+j) (p := p)
  have hj' := mem_range.mp hj
  have H := (ZMod.natCast_eq_natCast_iff _ _ p).2 h
  simp [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj',
    Nat.add_comm (a*p) b, Nat.add_comm (i*p) j, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hj'] at H
  rw [Nat.add_comm (a*p) b, Nat.add_comm (i*p) j, H, pow_add, Nat.mul_comm i p, pow_mul, ZMod.pow_card]
  ring

/-- A prime dividing a length divides its weighted sum as soon as it
divides the corresponding prime-length sum, regardless of the cofactor. -/
theorem total_blocks (x A B : ZMod p) (m : ℕ) :
    total x A B (m*p) = (∑ a ∈ range m, row x a) * total x A B p := by
  unfold total
  rw [blocks, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [row_digits x a b (mem_range.mp hb)]
  push_cast
  simp
  ring

theorem prime_divides_total (x A B : ℤ) (m : ℕ)
    (h : (p : ℤ) ∣ total x A B p) : (p : ℤ) ∣ total x A B (m*p) := by
  have cast_total (n : ℕ) :
      ((total x A B n : ℤ) : ZMod p) = total (x : ZMod p) A B n := by
    simp [total, row]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_total] at h ⊢
  rw [total_blocks, h, mul_zero]

/-- At squarefree lengths it suffices to check only the prime divisor lengths. -/
theorem squarefree_length (x A B : ℤ) {n : ℕ} (hn : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ total x A B p) :
    (n : ℤ) ∣ total x A B n := by
  rw [Int.natCast_dvd]
  by_cases hz : (total x A B n).natAbs = 0
  · simp [hz]
  nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hn]
  apply (Nat.prod_primeFactors_dvd_iff hz).2
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  let _ : Fact p.Prime := ⟨hp'⟩
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp', Int.natCast_dvd.mp ?_, hz⟩
  have hh := prime_divides_total x A B (n/p) (h p hp)
  rwa [Nat.div_mul_cancel hd] at hh

/-- (x,A,B) from the twelve means in section 3 of arXiv:1103.4325. -/
def parameters : List (ℤ × ℤ × ℤ) :=
  [(-2,6,4), (-64,8,7), (4,24,17), (1,3,2), (-9,5,4), (36,8,7),
   (196,120,109), (-324,34,31), (1296,130,121), (5776,816,769),
   (12,4,3), (-20,6,5)]

/-- Certificates are finite; the multiplier in the conclusion is unrestricted. -/
theorem twelve_at_multiples {p : ℕ} (hp : p ∈ [2,3,5,7,11,13])
    {t : ℤ × ℤ × ℤ} (ht : t ∈ parameters) (m : ℕ) :
    (p : ℤ) ∣ total t.1 t.2.1 t.2.2 (m*p) := by
  have cert : [2,3,5,7,11,13].all (fun (q : ℕ) =>
      decide q.Prime && parameters.all (fun u =>
        decide ((q : ℤ) ∣ total u.1 u.2.1 u.2.2 q))) = true := by decide
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cert p hp)
  let _ : Fact p.Prime := ⟨of_decide_eq_true hh.1⟩
  apply prime_divides_total
  exact of_decide_eq_true (List.all_eq_true.mp hh.2 t ht)

/-- The extra factor 2 for the two odd parameters is available at every length. -/
theorem total_even (x A B : ℤ) (hx : (x : ZMod 2) = 1) (hB : (B : ZMod 2) = 0)
    (n : ℕ) : (2 : ℤ) ∣ total x A B n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simp only [total, row, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_pow, hx, hB, add_zero]
  apply sum_eq_zero
  intro k hk
  by_cases he : k % 2 = 0
  · have h2 : (k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)
    simp [h2]
  · have h1 : k = (k/2)*2+1 := by omega
    have hr := row_digits (1 : ZMod 2) (k/2) 1 (by decide)
    have hz : row (1 : ZMod 2) 1 = 0 := by decide
    rw [← h1, hz, mul_zero] at hr
    change _ * row (1 : ZMod 2) k = 0
    rw [hr, mul_zero]

/-- At odd squarefree lengths, prime-level certificates suffice even for
the original denominator 2n of the odd-x cases. -/
theorem double_squarefree (x A B : ℤ) {n : ℕ} (hn : Squarefree n)
    (hc : Nat.Coprime 2 n) (hx : (x : ZMod 2) = 1) (hB : (B : ZMod 2) = 0)
    (h : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ total x A B p) :
    (2*(n : ℤ)) ∣ total x A B n :=
  hc.isCoprime.mul_dvd (total_even x A B hx hB n) (squarefree_length x A B hn h)

#print axioms double_squarefree
#print axioms prime_divides_total
#print axioms squarefree_length
#print axioms twelve_at_multiples
end Sun202750
