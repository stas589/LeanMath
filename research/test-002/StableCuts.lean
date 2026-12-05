import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
For each rank i the edges of that rank form a perfect matching. The two
sides read the common edge rank in opposite directions. XOR orders are
instances: the rank-i edge from x ends at x XOR d_i.
-/
namespace StableCuts

variable {M W : Type*} {n : ℕ}

/-- An edge coloring by ranks, with exactly one edge of each rank at each vertex. -/
structure Profile (M W : Type*) (n : ℕ) where
  label : M → W → Fin n
  row : Fin n → M ≃ W
  label_row : ∀ i x, label x (row i x) = i
  row_label : ∀ x w, row (label x w) x = w

variable (P : Profile M W n) (μ : M ≃ W)

def Profile.manRank (x : M) : Fin n := P.label x (μ x)
def Profile.womanRank (w : W) : Fin n := P.manRank μ (μ.symm w)

/-- Men prefer smaller ranks and women prefer larger ranks. -/
def Profile.Stable : Prop :=
  ∀ x w, ¬ (P.label x w < P.manRank μ x ∧ P.womanRank μ w < P.label x w)

private theorem eq_rank_iff (i : Fin n) (x : M) :
    P.manRank μ x = i ↔ P.womanRank μ (P.row i x) = i := by
  constructor
  · intro hx
    have h : P.row i x = μ x := by
      rw [← hx]
      exact P.row_label x (μ x)
    simpa [Profile.womanRank, h] using hx
  · intro hy
    let y := μ.symm (P.row i x)
    have h₁ : P.manRank μ y = i := hy
    have h₂ : μ y = P.row i x := μ.apply_symm_apply _
    have h₃ : P.row i y = μ y := by
      rw [← h₁]
      exact P.row_label y (μ y)
    have hyx : y = x := (P.row i).injective (h₃.trans h₂)
    simpa only [hyx] using h₁

/-- A permutation taking members of a finite set into the set preserves membership. -/
private theorem mem_iff_of_closed {α : Type*} (e : α ≃ α) (s : Finset α)
    (closed : ∀ a ∈ s, e a ∈ s) (x : α) : x ∈ s ↔ e x ∈ s := by
  have sub : s.map e.toEmbedding ⊆ s := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    exact closed a ha
  have same : s.map e.toEmbedding = s :=
    Finset.eq_of_subset_of_card_le sub (by simp)
  have h : e x ∈ s.map e.toEmbedding ↔ x ∈ s :=
    Finset.mem_map' e.toEmbedding
  rw [same] at h
  exact h.symm

/-- Each rank-i row carries the men's strict upper cut exactly onto the women's
strict upper cut. All these equalities together characterize stability. -/
theorem stable_iff_cuts [Fintype M] :
    P.Stable μ ↔ ∀ i x,
      (i < P.manRank μ x ↔ i < P.womanRank μ (P.row i x)) := by
  classical
  constructor
  · intro stable i x
    let e := (P.row i).trans μ.symm
    let s : Finset M := Finset.univ.filter (fun a => i < P.manRank μ a)
    have mem (a : M) : a ∈ s ↔ i < P.manRank μ a := by simp [s]
    have closed : ∀ a ∈ s, e a ∈ s := by
      intro a ha
      have hm := (mem a).mp ha
      have hn : ¬ P.womanRank μ (P.row i a) < i := by
        intro hl
        exact stable a (P.row i a) (by simpa only [P.label_row] using And.intro hm hl)
      have hne : P.womanRank μ (P.row i a) ≠ i := by
        intro he
        exact (ne_of_gt hm) ((eq_rank_iff P μ i a).mpr he)
      exact (mem (e a)).mpr (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hne))
    exact (mem x).symm.trans ((mem_iff_of_closed e s closed x).trans (mem (e x)))
  · intro cuts x w block
    have h := (cuts (P.label x w) x).mp block.1
    rw [P.row_label] at h
    exact (not_lt_of_gt h) block.2

/-- Adjacent rank rows identify the same upper cut on men. In an XOR profile
the displayed permutation of men is translation by d_i XOR d_j. -/
theorem adjacent_invariance [Fintype M] (stable : P.Stable μ)
    (i j : Fin n) (adj : j.val = i.val + 1) (x : M) :
    i < P.manRank μ x ↔
      i < P.manRank μ ((P.row j).symm (P.row i x)) := by
  let w := P.row i x
  let y := (P.row j).symm w
  have hy : P.row j y = w := (P.row j).apply_symm_apply w
  have hi : i < P.manRank μ x ↔ i < P.womanRank μ w :=
    ((stable_iff_cuts P μ).mp stable) i x
  have hj := ((stable_iff_cuts P μ).mp stable) j y
  have he := eq_rank_iff P μ j y
  rw [hy] at hj he
  have step (r : Fin n) : i < r ↔ j < r ∨ r = j := by omega
  change i < P.manRank μ x ↔ i < P.manRank μ y
  exact hi.trans ((step _).trans ((or_congr hj.symm he.symm).trans (step _).symm))

/-- A matching using only two consecutive offset ranks is always stable. -/
theorem stable_of_adjacent_ranks (i j : Fin n) (adj : j.val = i.val + 1)
    (uses : ∀ x, P.manRank μ x = i ∨ P.manRank μ x = j) : P.Stable μ := by
  intro x w block
  have hm := uses x
  have hw : P.womanRank μ w = i ∨ P.womanRank μ w = j := uses (μ.symm w)
  obtain ⟨hm', hw'⟩ := block
  omega

section Translations

variable {V : Type*} [AddCommGroup V]

/-- Row i pairs x with d(i)+x. On bit vectors viewed as F₂ᵏ, addition is XOR. -/
def offsetProfile (d : Fin n ≃ V) : Profile V V n where
  label x w := d.symm (w - x)
  row i := {
    toFun := fun x => d i + x
    invFun := fun w => w - d i
    left_inv := fun x => by simp [add_comm (d i) x]
    right_inv := fun w => by simp [add_comm (d i) (w - d i)] }
  label_row i x := by
    change d.symm (d i + x - x) = i
    simp
  row_label x w := by
    change d (d.symm (w - x)) + x = w
    simp

/-- In characteristic two, subtraction equals addition, so the displacement
in this theorem is exactly d(i) XOR d(j). -/
theorem offset_cut_translation [Fintype V] (d : Fin n ≃ V) (m : V ≃ V)
    (stable : (offsetProfile d).Stable m) (i j : Fin n)
    (adj : j.val = i.val + 1) (x : V) :
    i < d.symm (m x - x) ↔
      i < d.symm (m (d i + x - d j) - (d i + x - d j)) :=
  adjacent_invariance (offsetProfile d) m stable i j adj x

end Translations

#print axioms stable_iff_cuts
#print axioms adjacent_invariance
#print axioms stable_of_adjacent_ranks
#print axioms offset_cut_translation

end StableCuts
