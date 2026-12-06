import ReducedRatios
import Simultaneous

namespace ErdosStrausOrdered.Ratios
open ErdosStrausOrdered.PrimeWindows

private theorem characters_one (p d K : ℕ) (dp : 0<d)
    (small : ∀ q, q.Prime → q ∣ d → q≤K)
    (good : ∀ q, q.Prime → q≤K → jacobiSym q p=1) : jacobiSym d p=1 := by
  induction d using induction_on_primes with
  | zero => omega
  | one => exact jacobiSym.one_left _
  | prime_mul q n prime ih =>
    rw [Nat.cast_mul,jacobiSym.mul_left,good q prime (small q prime (dvd_mul_right ..)),one_mul]
    exact ih (by by_contra! h; simp [show n=0 by omega] at dp)
      (fun r hr hd => small r hr (hd.trans (dvd_mul_left ..)))

/-- There are arbitrarily large hard primes admitting strict solutions at
every prescribed bounded shift, but the reduced ratio of *any* pair of
denominators in *any* solution has a prime factor exceeding K. -/
theorem rough_ratios (B K T : ℕ) :
    ∃ p, p.Prime ∧ T<p ∧ p%24=1 ∧
      (∀ s≤B, s%4=3 → AtShift p s) ∧ AtShift p 3 ∧
      ∀ a b, 0<a → a<b → a.Coprime b → HasRatio p a b →
        ∃ q, q.Prime ∧ K<q ∧ q ∣ a*b := by
  let M := 24*(K+2).factorial
  have pos : 0<M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  let fs := 3::((List.range (B+1)).filter (fun s => s%4=3))
  obtain ⟨N,c,npos,cp,cover⟩ := refine_shifts fs (by
    simp [fs]) M 1 pos (by unfold M; exact dvd_mul_of_dvd_left (by decide) _)
    (by rfl) (by simp)
  obtain ⟨p,big,prime,pm⟩ := Nat.forall_exists_prime_gt_and_modEq (T+B+K+3) npos.ne' cp
  obtain ⟨eq,ok⟩ := cover p pm
  have r24 := eq.of_dvd (show 24 ∣ M from dvd_mul_right ..)
  change p%24=1 at r24
  refine ⟨p,prime,by omega,r24,fun s sb sr => ok s (by simp [fs,sr]; omega) (by omega),
    ok 3 (by simp [fs]) (by omega),?_⟩
  have good (q : ℕ) (hq : q.Prime) (le : q≤K) : jacobiSym q p=1 := by
    rcases hq.eq_two_or_odd with rfl|odd
    · rw [show (↑(2:ℕ):ℤ)=2 by rfl,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_mod_eight,show p%8=1 by omega]
      decide
    · have d : q ∣ M := (Nat.dvd_factorial hq.pos (by omega : q≤K+2)).trans (dvd_mul_left ..)
      have mod := eq.of_dvd d
      have mi : (p:ℤ) ≡ 1 [ZMOD q] := by exact_mod_cast mod
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr odd) (by omega),
        jacobiSym.mod_left' mi,jacobiSym.one_left]
  intro a b ha ab cop h
  by_contra! none
  have away : ¬ p ∣ a*b := none p prime (by omega)
  have bad := arbitrary_pair_character p a b prime (by omega) ha ab cop away h
  have pos := Nat.mul_pos ha (show 0<b by omega)
  rw [characters_one p (a*b) K pos (fun q hp hd => le_of_not_gt (fun h => none q hp h hd)) good] at bad
  contradiction

#print axioms rough_ratios
end ErdosStrausOrdered.Ratios
