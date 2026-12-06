import SupportSharp
import CertificateCore
import Mathlib.Tactic.NormNum.Prime

namespace ErdosStrausOrdered.ShortSupport.Example
open ErdosStrausOrdered.Certificates
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
private theorem empty_primes : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp
private theorem cons_prime {p : ℕ} {ps : List ℕ} (h : Nat.Prime p) (t : ∀ q ∈ ps, Nat.Prime q) : ∀ q ∈ p::ps, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with e|e
  · exact e ▸ h
  · exact t q e

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_1619 : Nat.Prime 1619 := by norm_num
private theorem prime_4643 : Nat.Prime 4643 := by
  apply lucas_list 4643 5 [2,11,211] (by decide)
    (cons_prime prime_2 (cons_prime prime_11 (cons_prime prime_211 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_32381 : Nat.Prime 32381 := by
  apply lucas_list 32381 2 [2,2,5,1619] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_1619 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_64763 : Nat.Prime 64763 := by
  apply lucas_list 64763 2 [2,32381] (by decide)
    (cons_prime prime_2 (cons_prime prime_32381 empty_primes)) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_92861 : Nat.Prime 92861 := by
  apply lucas_list 92861 2 [2,2,5,4643] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_4643 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_185723 : Nat.Prime 185723 := by
  apply lucas_list 185723 2 [2,92861] (by decide)
    (cons_prime prime_2 (cons_prime prime_92861 empty_primes)) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_52461833 : Nat.Prime 52461833 := by
  apply lucas_list 52461833 3 [2,2,2,113,131,443] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_113 (cons_prime prime_131 (cons_prime prime_443 empty_primes)))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_24728670548037343 : Nat.Prime 24728670548037343 := by
  apply lucas_list 24728670548037343 3 [2,3,3,3,47,185723,52461833] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_3 (cons_prime prime_3 (cons_prime prime_47 (cons_prime prime_185723 (cons_prime prime_52461833 empty_primes))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_4218358614110496799363507 : Nat.Prime 4218358614110496799363507 := by
  apply lucas_list 4218358614110496799363507 2 [2,3,439,64763,24728670548037343] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_439 (cons_prime prime_64763 (cons_prime prime_24728670548037343 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_101240606738651923184724169 : Nat.Prime 101240606738651923184724169 := by
  apply lucas_list 101240606738651923184724169 7 [2,2,2,3,4218358614110496799363507] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_4218358614110496799363507 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide

/-- At this prime in the hard progression, offset 27 succeeds and
every divisor certificate at this offset needs at least nine prime factors. -/
theorem sharp_at_27 : Nat.Prime 101240606738651923184724169 ∧ 101240606738651923184724169%24=1 ∧
    (∃ y z, Sol 101240606738651923184724169 (347^10) y z) ∧
    ∀ k, Witness 27 (347^k) ↔ 9≤k := by
  have mid : (347:ZMod 27)^9 = -1 := by decide
  have ord : orderOf (347:ZMod 27)=18 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    intro l hl hd
    have : l=2 ∨ l=3 := by
      have h : l ∣ 2*3^2 := hd
      rcases (Nat.Prime.dvd_mul hl).mp h with d|d
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp d)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp (hl.dvd_of_dvd_pow d))
    rcases this with rfl|rfl <;> decide
  have all := fun k => power_threshold 27 347 9 k (by norm_num) (by decide) (by decide) ord mid
  exact ⟨prime_101240606738651923184724169,by decide,(divisor_witness _ _ _ prime_101240606738651923184724169 (by decide) (by decide) (by decide)).2 ((all 10).2 (by decide)),all⟩

#print axioms sharp_at_27
end ErdosStrausOrdered.ShortSupport.Example
