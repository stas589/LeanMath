import CertificateCore
import Mathlib.Tactic.NormNum.Prime

namespace ErdosStrausOrdered.Certificates.Sample

private theorem empty_primes : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp
private theorem cons_prime {p : ℕ} {ps : List ℕ} (h : Nat.Prime p)
    (tail : ∀ q ∈ ps, Nat.Prime q) : ∀ q ∈ p::ps, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with e|e
  · exact e ▸ h
  · exact tail q e

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_757 : Nat.Prime 757 := by norm_num
private theorem prime_809 : Nat.Prime 809 := by norm_num
private theorem prime_853 : Nat.Prime 853 := by norm_num
private theorem prime_1019 : Nat.Prime 1019 := by norm_num
private theorem prime_1151 : Nat.Prime 1151 := by norm_num
private theorem prime_1549 : Nat.Prime 1549 := by norm_num
private theorem prime_1553 : Nat.Prime 1553 := by norm_num
private theorem prime_1601 : Nat.Prime 1601 := by norm_num
private theorem prime_2089 : Nat.Prime 2089 := by
  apply lucas_list 2089 7 [2,2,2,3,3,29] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_3 (cons_prime prime_29 empty_primes)))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_2267 : Nat.Prime 2267 := by
  apply lucas_list 2267 2 [2,11,103] (by decide)
    (cons_prime prime_2 (cons_prime prime_11 (cons_prime prime_103 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_2389 : Nat.Prime 2389 := by
  apply lucas_list 2389 2 [2,2,3,199] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_199 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_3413 : Nat.Prime 3413 := by
  apply lucas_list 3413 2 [2,2,853] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_853 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_4019 : Nat.Prime 4019 := by
  apply lucas_list 4019 2 [2,7,7,41] (by decide)
    (cons_prime prime_2 (cons_prime prime_7 (cons_prime prime_7 (cons_prime prime_41 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_4637 : Nat.Prime 4637 := by
  apply lucas_list 4637 2 [2,2,19,61] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_19 (cons_prime prime_61 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_5003 : Nat.Prime 5003 := by
  apply lucas_list 5003 2 [2,41,61] (by decide)
    (cons_prime prime_2 (cons_prime prime_41 (cons_prime prime_61 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_5981 : Nat.Prime 5981 := by
  apply lucas_list 5981 3 [2,2,5,13,23] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_13 (cons_prime prime_23 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_7673 : Nat.Prime 7673 := by
  apply lucas_list 7673 3 [2,2,2,7,137] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_7 (cons_prime prime_137 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_9283 : Nat.Prime 9283 := by
  apply lucas_list 9283 2 [2,3,7,13,17] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_7 (cons_prime prime_13 (cons_prime prime_17 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_9391 : Nat.Prime 9391 := by
  apply lucas_list 9391 3 [2,3,5,313] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 (cons_prime prime_313 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_9623 : Nat.Prime 9623 := by
  apply lucas_list 9623 5 [2,17,283] (by decide)
    (cons_prime prime_2 (cons_prime prime_17 (cons_prime prime_283 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_9859 : Nat.Prime 9859 := by
  apply lucas_list 9859 2 [2,3,31,53] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_31 (cons_prime prime_53 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_10007 : Nat.Prime 10007 := by
  apply lucas_list 10007 5 [2,5003] (by decide)
    (cons_prime prime_2 (cons_prime prime_5003 empty_primes)) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_12281 : Nat.Prime 12281 := by
  apply lucas_list 12281 3 [2,2,2,5,307] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_307 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_22937 : Nat.Prime 22937 := by
  apply lucas_list 22937 3 [2,2,2,47,61] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_47 (cons_prime prime_61 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_27847 : Nat.Prime 27847 := by
  apply lucas_list 27847 6 [2,3,3,7,13,17] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_3 (cons_prime prime_7 (cons_prime prime_13 (cons_prime prime_17 empty_primes)))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_34369 : Nat.Prime 34369 := by
  apply lucas_list 34369 7 [2,2,2,2,2,2,3,179] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_179 empty_primes)))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_48449 : Nat.Prime 48449 := by
  apply lucas_list 48449 3 [2,2,2,2,2,2,757] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_757 empty_primes))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_64919 : Nat.Prime 64919 := by
  apply lucas_list 64919 7 [2,7,4637] (by decide)
    (cons_prime prime_2 (cons_prime prime_7 (cons_prime prime_4637 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_67391 : Nat.Prime 67391 := by
  apply lucas_list 67391 7 [2,5,23,293] (by decide)
    (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_23 (cons_prime prime_293 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_93911 : Nat.Prime 93911 := by
  apply lucas_list 93911 11 [2,5,9391] (by decide)
    (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_9391 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_99961 : Nat.Prime 99961 := by
  apply lucas_list 99961 31 [2,2,2,3,5,7,7,17] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 (cons_prime prime_7 (cons_prime prime_7 (cons_prime prime_17 empty_primes)))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_120823 : Nat.Prime 120823 := by
  apply lucas_list 120823 6 [2,3,13,1549] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_13 (cons_prime prime_1549 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_137477 : Nat.Prime 137477 := by
  apply lucas_list 137477 2 [2,2,34369] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_34369 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_183497 : Nat.Prime 183497 := by
  apply lucas_list 183497 3 [2,2,2,22937] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_22937 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_808693 : Nat.Prime 808693 := by
  apply lucas_list 808693 2 [2,2,3,67391] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_67391 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_999611 : Nat.Prime 999611 := by
  apply lucas_list 999611 2 [2,5,99961] (by decide)
    (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_99961 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_1200943 : Nat.Prime 1200943 := by
  apply lucas_list 1200943 3 [2,3,3,137,487] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_3 (cons_prime prime_137 (cons_prime prime_487 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_1615121 : Nat.Prime 1615121 := by
  apply lucas_list 1615121 3 [2,2,2,2,5,13,1553] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_13 (cons_prime prime_1553 empty_primes))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_1999223 : Nat.Prime 1999223 := by
  apply lucas_list 1999223 5 [2,999611] (by decide)
    (cons_prime prime_2 (cons_prime prime_999611 empty_primes)) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_2899753 : Nat.Prime 2899753 := by
  apply lucas_list 2899753 5 [2,2,2,3,120823] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_120823 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_2996537 : Nat.Prime 2996537 := by
  apply lucas_list 2996537 3 [2,2,2,463,809] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_463 (cons_prime prime_809 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_3230243 : Nat.Prime 3230243 := by
  apply lucas_list 3230243 2 [2,1615121] (by decide)
    (cons_prime prime_2 (cons_prime prime_1615121 empty_primes)) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_3234773 : Nat.Prime 3234773 := by
  apply lucas_list 3234773 2 [2,2,808693] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_808693 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_7177201 : Nat.Prime 7177201 := by
  apply lucas_list 7177201 14 [2,2,2,2,3,5,5,5981] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 (cons_prime prime_5 (cons_prime prime_5981 empty_primes)))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_12727651 : Nat.Prime 12727651 := by
  apply lucas_list 12727651 3 [2,3,5,5,13,61,107] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 (cons_prime prime_5 (cons_prime prime_13 (cons_prime prime_61 (cons_prime prime_107 empty_primes))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_34114159 : Nat.Prime 34114159 := by
  apply lucas_list 34114159 6 [2,3,3,13,19,7673] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_3 (cons_prime prime_13 (cons_prime prime_19 (cons_prime prime_7673 empty_primes)))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_38444033 : Nat.Prime 38444033 := by
  apply lucas_list 38444033 3 [2,2,2,2,2,2,2,2,2,2,11,3413] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_11 (cons_prime prime_3413 empty_primes)))))))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_48997297 : Nat.Prime 48997297 := by
  apply lucas_list 48997297 10 [2,2,2,2,3,3,41,43,193] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_3 (cons_prime prime_41 (cons_prime prime_43 (cons_prime prime_193 empty_primes))))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_70390483 : Nat.Prime 70390483 := by
  apply lucas_list 70390483 2 [2,3,29,397,1019] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_29 (cons_prime prime_397 (cons_prime prime_1019 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_325938541 : Nat.Prime 325938541 := by
  apply lucas_list 325938541 2 [2,2,3,5,19,29,9859] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 (cons_prime prime_19 (cons_prime prime_29 (cons_prime prime_9859 empty_primes))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_329520283 : Nat.Prime 329520283 := by
  apply lucas_list 329520283 5 [2,3,7,13,17,131,271] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_7 (cons_prime prime_13 (cons_prime prime_17 (cons_prime prime_131 (cons_prime prime_271 empty_primes))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_666363239 : Nat.Prime 666363239 := by
  apply lucas_list 666363239 11 [2,103,3234773] (by decide)
    (cons_prime prime_2 (cons_prime prime_103 (cons_prime prime_3234773 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_999544859 : Nat.Prime 999544859 := by
  apply lucas_list 999544859 2 [2,13,38444033] (by decide)
    (cons_prime prime_2 (cons_prime prime_13 (cons_prime prime_38444033 empty_primes))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_3748293221 : Nat.Prime 3748293221 := by
  apply lucas_list 3748293221 3 [2,2,5,7,7,1601,2389] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_7 (cons_prime prime_7 (cons_prime prime_1601 (cons_prime prime_2389 empty_primes))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_5997269153 : Nat.Prime 5997269153 := by
  apply lucas_list 5997269153 3 [2,2,2,2,2,7,7,1601,2389] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_7 (cons_prime prime_7 (cons_prime prime_1601 (cons_prime prime_2389 empty_primes))))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_14993172881 : Nat.Prime 14993172881 := by
  apply lucas_list 14993172881 6 [2,2,2,2,5,7,7,1601,2389] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_5 (cons_prime prime_7 (cons_prime prime_7 (cons_prime prime_1601 (cons_prime prime_2389 empty_primes))))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_29986345757 : Nat.Prime 29986345757 := by
  apply lucas_list 29986345757 2 [2,2,19,31,12727651] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_19 (cons_prime prime_31 (cons_prime prime_12727651 empty_primes))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_29986345771 : Nat.Prime 29986345771 := by
  apply lucas_list 29986345771 3 [2,3,5,999544859] (by decide)
    (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 (cons_prime prime_999544859 empty_primes)))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide
private theorem prime_119945383009 : Nat.Prime 119945383009 := by
  apply lucas_list 119945383009 74 [2,2,2,2,2,3,11,619,183497] (by decide)
    (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_11 (cons_prime prime_619 (cons_prime prime_183497 empty_primes))))))))) (by decide) (by decide)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide

private def known : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,41,43,47,53,61,71,79,107,233,251,283,293,347,383,1151,1601,2089,2267,2389,4019,9283,9391,9623,10007,12281,27847,48449,64919,93911,137477,1200943,1999223,2899753,2996537,3230243,7177201,12727651,34114159,48997297,70390483,325938541,329520283,666363239,999544859,3748293221,5997269153,14993172881,29986345757,29986345771]
private theorem support : ∀ q ∈ known, Nat.Prime q := (cons_prime prime_2 (cons_prime prime_3 (cons_prime prime_5 (cons_prime prime_7 (cons_prime prime_11 (cons_prime prime_13 (cons_prime prime_17 (cons_prime prime_19 (cons_prime prime_23 (cons_prime prime_29 (cons_prime prime_31 (cons_prime prime_41 (cons_prime prime_43 (cons_prime prime_47 (cons_prime prime_53 (cons_prime prime_61 (cons_prime prime_71 (cons_prime prime_79 (cons_prime prime_107 (cons_prime prime_233 (cons_prime prime_251 (cons_prime prime_283 (cons_prime prime_293 (cons_prime prime_347 (cons_prime prime_383 (cons_prime prime_1151 (cons_prime prime_1601 (cons_prime prime_2089 (cons_prime prime_2267 (cons_prime prime_2389 (cons_prime prime_4019 (cons_prime prime_9283 (cons_prime prime_9391 (cons_prime prime_9623 (cons_prime prime_10007 (cons_prime prime_12281 (cons_prime prime_27847 (cons_prime prime_48449 (cons_prime prime_64919 (cons_prime prime_93911 (cons_prime prime_137477 (cons_prime prime_1200943 (cons_prime prime_1999223 (cons_prime prime_2899753 (cons_prime prime_2996537 (cons_prime prime_3230243 (cons_prime prime_7177201 (cons_prime prime_12727651 (cons_prime prime_34114159 (cons_prime prime_48997297 (cons_prime prime_70390483 (cons_prime prime_325938541 (cons_prime prime_329520283 (cons_prime prime_666363239 (cons_prime prime_999544859 (cons_prime prime_3748293221 (cons_prime prime_5997269153 (cons_prime prime_14993172881 (cons_prime prime_29986345757 (cons_prime prime_29986345771 empty_primes))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private def rows : List (List ℕ) := [
  [7,13,329520283],
  [2,43,107,347,9391],
  [3,3,5,666363239],
  [2,2,19,31,12727651],
  [29986345757],
  [2,3,71,70390483],
  [10007,2996537],
  [2,2,2,2,2,5,7,7,1601,2389],
  [3,293,34114159],
  [2,14993172881],
  [11,79,251,137477],
  [2,2,3,3,17,48997297],
  [5,5997269153],
  [2,13,12281,93911],
  [3,7,29,41,1200943],
  [2,2,2,3748293221],
  [9283,3230243],
  [2,3,5,999544859],
  [29986345771],
  [2,2,23,325938541],
  [3,3,3,383,2899753],
  [2,7,11,4019,48449],
  [5,5,19,2267,27847],
  [2,2,2,2,3,9623,64919],
  [53,283,1999223],
  [2,2089,7177201],
  [3,13,47,61,233,1151]]

private theorem window_checked : window 119945383009 29986345753 known rows=true := by
  unfold rows
  simp only [window,Bool.and_eq_true,and_true]
  repeat' constructor <;> decide

/-- Exact minimum first denominator, including among unordered positive decompositions. -/
theorem minimum_119945383009 : Nat.Prime 119945383009 ∧ Sol 119945383009 29986345780 32402916483084967483 5674407133131507914172568716666620 ∧
    ∀ a b c : ℕ, 0<a → 0<b → 0<c → (4/119945383009 : ℚ)=1/a+1/b+1/c → 29986345780≤a := by
  refine ⟨prime_119945383009,⟨by decide,by decide,by decide,by norm_num⟩,?_⟩
  intro a b c ha hb hc eqn
  by_contra! hsmall
  have lower := lower_of_positive 119945383009 a b c (by decide) ha hb hc eqn
  exact window_sound 119945383009 29986345753 known rows prime_119945383009 support window_checked a
    (by omega) (by change a<29986345780; omega) b c hb hc eqn
#print axioms minimum_119945383009
end ErdosStrausOrdered.Certificates.Sample
