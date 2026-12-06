import Mathlib

namespace ErdosStrausOrdered.ShiftSpectrum

def words : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let w := words qs
    w ++ w.map (q*·) ++ w.map (q^2*·)

theorem divides {qs : List ℕ} {d : ℕ} (mem : d ∈ words qs) : d ∣ qs.prod^2 := by
  induction qs generalizing d with
  | nil => simpa [words] using (show d=1 by simpa [words] using mem)
  | cons q qs ih =>
    simp only [words,List.mem_append,List.mem_map] at mem
    rw [List.prod_cons,mul_pow]
    rcases mem with ((old|⟨a,ha,rfl⟩)|⟨a,ha,rfl⟩)
    · exact (ih old).trans (dvd_mul_left ..)
    · exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) (ih ha)
    · exact Nat.mul_dvd_mul_left _ (ih ha)

private theorem transform (n : ℕ) (χ : DirichletCharacter ℂ n) (qs : List ℕ) :
    ((words qs).map (fun (d : ℕ) => χ (d:ZMod n))).sum =
      (qs.map (fun (q : ℕ) => 1+χ (q:ZMod n)+(χ (q:ZMod n))^2)).prod := by
  induction qs with
  | nil => simp [words]
  | cons q qs ih =>
    simp only [words,List.map_append,List.sum_append,List.map_map,List.map_cons,List.prod_cons]
    simp only [Function.comp_def,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow]
    rw [←ih]
    simp only [add_mul,one_mul,List.sum_map_mul_left]

/-- Exact character sum for ternary exponents at a unit residue. -/
theorem count (n : ℕ) [NeZero n] (a : ZMod n) (ha : IsUnit a) (qs : List ℕ) :
    ∑ χ : DirichletCharacter ℂ n, χ a⁻¹ *
      (qs.map (fun (q : ℕ) => 1+χ (q:ZMod n)+(χ (q:ZMod n))^2)).prod =
      (n.totient:ℂ)*((words qs).countP (fun (d : ℕ) => a=(d:ZMod n)):ℕ) := by
  classical
  simp_rw [←transform]
  generalize words qs = w
  induction w with
  | nil => simp
  | cons d w ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha,ih]
    by_cases h : a=(d:ZMod n) <;> simp [h]
    ring

#print axioms divides
#print axioms count
end ErdosStrausOrdered.ShiftSpectrum
