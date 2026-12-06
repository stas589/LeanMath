import CharacterTest

namespace ErdosStrausOrdered.PrimeWalk

/-- At each step select a prime nonresidue of p that divides the
first denominator belonging to the current positive prime shift. -/
def Edge (p s q : ℕ) : Prop :=
  q.Prime ∧ q ∣ (p+s)/4 ∧ jacobiSym q p = -1

/-- Among prime shifts 3 mod 4, quadratic reciprocity prohibits a
two-cycle of negative-character transitions. -/
theorem no_reversal (p s q : ℕ) (pr : p%8=1) (sr : s%4=3) (qr : q%4=3)
    (edge : Edge p s q) (back : Edge p q s) : False := by
  obtain ⟨hq,hd,neg⟩ := edge
  obtain ⟨hs,he,neg'⟩ := back
  have f := shift_character p s ((p+s)/4) q pr (by omega) hq hd
  have g := shift_character p q ((p+q)/4) s pr (by omega) hs he
  rw [jacobiSym.quadratic_reciprocity_three_mod_four qr sr] at f
  omega

private theorem next_of_factors (p s q : ℕ) (fs : List ℕ)
    (eq : fs.prod=(p+s)/4) (ps : ∀ u ∈ fs, u.Prime)
    (member : q ∈ fs) (negative : jacobiSym q p = -1)
    (only : ∀ u ∈ fs, jacobiSym u p = -1 → u=q) :
    ∀ v, Edge p s v ↔ v=q := by
  intro v
  constructor
  · rintro ⟨hv,hd,n⟩
    exact only v (Certificates.member_of_prime_dvd_product fs ps v hv (eq ▸ hd)) n
  · rintro rfl
    exact ⟨ps v member,eq ▸ List.dvd_prod member,negative⟩

private theorem blocked (p s : ℕ) (fs : List ℕ)
    (hp : p.Prime) (ps : ∀ v ∈ fs, v.Prime)
    (rej : Certificates.rejects p ((p+s)/4) fs fs=true) :
    ¬ ∃ y z, Sol p ((p+s)/4) y z := by
  rintro ⟨y,z,h⟩
  have hx := h.1
  have xy := h.2.1
  have yz := h.2.2.1
  exact Certificates.rejects_sound _ _ fs fs hp ps rej y z (by omega) (by omega) h.2.2.2

/-- Starting at the least eligible prime already gives a closed,
fully obstructed 3-cycle. Even freedom to choose *any* negative
prime factor gives no exit. This is a counterexample to this walk
as a universal proof strategy, on an input with a strict solution. -/
theorem closed_obstructed_triangle :
    Nat.Prime 24049 ∧ 24049%24=1 ∧ jacobiSym 19 24049 = -1 ∧
    (∀ s : ℕ, s<19 → s.Prime → s%4=3 → jacobiSym s 24049=1) ∧
    (∀ v, Edge 24049 19 v ↔ v=547) ∧
    (∀ v, Edge 24049 547 v ↔ v=43) ∧
    (∀ v, Edge 24049 43 v ↔ v=19) ∧
    (∀ s ∈ [19,547,43], ¬ ∃ y z, Sol 24049 ((24049+s)/4) y z) ∧
    (∃ x y z, Sol 24049 x y z) := by
  have hp : Nat.Prime 24049 := by norm_num
  have pa : ∀ u ∈ [11,547], Nat.Prime u := by simp; norm_num
  have pb : ∀ u ∈ [11,13,43], Nat.Prime u := by simp; norm_num
  have pc : ∀ u ∈ [19,317], Nat.Prime u := by simp; norm_num
  refine ⟨hp,rfl,by norm_num,?_,?_,?_,?_,?_,?_⟩
  · intro s bound prime rem
    interval_cases s <;> norm_num at *
  · apply next_of_factors _ _ _ [11,547] rfl pa (by simp) (by norm_num)
    simp; norm_num
  · apply next_of_factors _ _ _ [11,13,43] rfl pb (by simp) (by norm_num)
    simp; norm_num
  · apply next_of_factors _ _ _ [19,317] rfl pc (by simp) (by norm_num)
    simp; norm_num
  · intro s h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact blocked _ 19 [11,547] hp pa (by decide)
    · exact blocked _ 547 [11,13,43] hp pb (by decide)
    · exact blocked _ 43 [19,317] hp pc (by decide)
  · exact ⟨6014,(two_targets 24049 6014 7 hp (by decide) (by decide) rfl).2
      ⟨62,by decide,Or.inl (by decide)⟩⟩

#print axioms no_reversal
#print axioms closed_obstructed_triangle
end ErdosStrausOrdered.PrimeWalk
