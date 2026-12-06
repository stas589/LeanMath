import PrimeRange

namespace ErdosStrausOrdered.ShortExcess

/-- At every sufficiently large unramified prime the quadratic columns
labelled by i and j have disjoint roots. -/
theorem disjoint (q d p i j : ℕ) (prime : q.Prime) (ij : i<j)
    (large : 2*j<q) (away : ¬q ∣ 4*d)
    (first : q ∣ p^2+4*d*i^2) : ¬q ∣ p^2+4*d*j^2 := by
  intro second
  have add : p^2+4*d*j^2=(p^2+4*d*i^2)+4*d*((j-i)*(i+j)) := by
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le ij.le
    simp
    ring
  rw [add] at second
  have product := (Nat.dvd_add_right first).mp second
  rcases prime.dvd_mul.mp product with h|h
  · exact away h
  · rcases prime.dvd_mul.mp h with h|h <;>
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h

/-- All short shifts from a set of small multipliers and distinct
remaining primes reach at most |M| times 2^|S| residues. -/
theorem reachable {ι G : Type*} [DecidableEq ι] [CommMonoid G] [DecidableEq G]
    (M : Finset G) (S : Finset ι) (label : ι → G) :
    ((M ×ˢ S.powerset).image (fun x => x.1*∏ i ∈ x.2, label i)).card
      ≤ M.card * 2^S.card := by
  simpa using (Finset.card_image_le (s:=M ×ˢ S.powerset)
    (f:=fun x => x.1*∏ i ∈ x.2, label i))

theorem at_193 : Sol 193 50 1450 27985 ∧ 4*50*1450-193*(50+1450)=5*10^2 := by
  norm_num [Sol]

#print axioms disjoint
#print axioms reachable
#print axioms at_193
end ErdosStrausOrdered.ShortExcess
