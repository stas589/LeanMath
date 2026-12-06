import TwoTargets

namespace ErdosStrausOrdered

private def products (s : ℕ) [NeZero s] : List ℕ → Finset (ZMod s)
  | [] => {1}
  | q::qs => products s qs ∪ (products s qs).image ((q:ZMod s)*·)

private theorem subset_divisor {s : ℕ} [NeZero s] (fs : List ℕ) (u : ZMod s)
    (h : u ∈ products s fs) : ∃ d : ℕ, d ∣ fs.prod ∧ (d:ZMod s)=u := by
  induction fs generalizing u with
  | nil => exact ⟨1,by simp,by simpa [products,eq_comm] using h⟩
  | cons q qs ih =>
    rw [products,Finset.mem_union,Finset.mem_image] at h
    rcases h with old|⟨v,hv,rfl⟩
    · obtain ⟨d,hd,eq⟩ := ih _ old
      exact ⟨d,hd.trans (dvd_mul_left ..),eq⟩
    · obtain ⟨d,hd,eq⟩ := ih _ hv
      exact ⟨q*d,Nat.mul_dvd_mul_left q hd,by simp [eq]⟩

private theorem one_mem_products (s : ℕ) [NeZero s] (fs : List ℕ) :
    1 ∈ products s fs := by
  induction fs with
  | nil => simp [products]
  | cons _ _ ih => exact Finset.mem_union_left _ ih

private theorem powers_in {s : ℕ} [NeZero s] (A : Finset (ZMod s)) (q : ZMod s)
    (one : 1 ∈ A) (stable : ∀ a ∈ A, q*a ∈ A) (n : ℕ) : q^n ∈ A := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ'] using stable _ ih

private theorem products_lower (s r : ℕ) [NeZero s] (fs : List ℕ)
    (ord : ∀ q ∈ fs, r ≤ orderOf (q:ZMod s)) :
    min r (fs.length+1) ≤ (products s fs).card := by
  induction fs with
  | nil => simp [products]
  | cons q qs ih =>
    let A := products s qs
    let B := products s (q::qs)
    have sub : A ⊆ B := Finset.subset_union_left
    have old := ih (fun v hv => ord v (by simp [hv]))
    change min r (qs.length+1)≤A.card at old
    have lim := ord q (by simp)
    change min r ((q::qs).length+1)≤B.card
    simp only [List.length_cons]
    by_cases large : r≤B.card
    · exact (min_le_left ..).trans large
    have grows : A.card<B.card := by
      by_contra! h
      have eq := Finset.eq_of_subset_of_card_le sub h
      have stable (a : ZMod s) (ha : a ∈ A) : (q:ZMod s)*a ∈ A := by
        rw [eq]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
      have bound : r≤A.card := Finset.le_card_of_inj_on_range ((q:ZMod s)^·)
        (fun i _ => powers_in A q (one_mem_products ..) stable i)
        (fun i hi j hj eq => pow_injOn_Iio_orderOf (lt_of_lt_of_le hi lim) (lt_of_lt_of_le hj lim) eq)
      have := Finset.card_le_card sub
      omega
    omega

private theorem opposite_orbit (s r : ℕ) [NeZero s] (q : ℕ) (fs : List ℕ)
    (size : s=2*r+1) (flip : (q:ZMod s)^r = -1)
    (lower : r≤(products s fs).card) :
    ∃ a : ZMod s, a ∈ products s (q::fs) ∧ -a ∈ products s (q::fs) := by
  let A := products s fs
  let B := products s (q::fs)
  have sub : A ⊆ B := Finset.subset_union_left
  by_contra! avoid
  change ∀ a ∈ B, -a ∉ B at avoid
  have dis : Disjoint B (B.image (-·)) := Finset.disjoint_left.mpr (by
    intro b hb h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact avoid a ha hb)
  have ub := Finset.card_le_univ (B ∪ B.image (-·))
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ neg_injective,
    ZMod.card] at ub
  have eq := Finset.eq_of_subset_of_card_le sub (by change r≤A.card at lower; omega)
  have stable (a : ZMod s) (ha : a ∈ A) : (q:ZMod s)*a ∈ A := by
    rw [eq]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have h := powers_in A q (one_mem_products ..) stable r
  rw [flip] at h
  exact avoid 1 (sub (one_mem_products ..)) (sub h)

/-- A high-order factor count turns a negative character into a strict
solution. The list consists of factors with multiplicity; primality of
these factors is unnecessary. -/
theorem high_order_factors (p x s r q : ℕ) (hp : p.Prime) (hs : s.Prime)
    (big : 2<s) (sn : s<p) (shift : 4*x=p+s) (size : s=2*r+1)
    (fs : List ℕ) (div : q*fs.prod ∣ x) (len : r≤fs.length+1)
    (ord : ∀ u ∈ fs, r ≤ orderOf (u:ZMod s)) (neg : jacobiSym q s = -1) :
    ∃ y z, Sol p x y z := by
  let : Fact s.Prime := ⟨hs⟩
  let : NeZero s := ⟨hs.ne_zero⟩
  have flip := legendreSym.eq_pow s (q:ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym,neg,show s/2=r by omega] at flip
  push_cast at flip
  have low := products_lower s r fs ord
  rw [min_eq_left len] at low
  obtain ⟨a,ha,hb⟩ := opposite_orbit s r q fs size flip.symm low
  obtain ⟨d,hd,eqd⟩ := subset_divisor _ _ ha
  obtain ⟨e,he,eqe⟩ := subset_divisor _ _ hb
  obtain ⟨k,hk⟩ := (he.trans div : e ∣ x)
  apply (two_targets p x s hp big sn shift).2
  refine ⟨d*k,?_,Or.inl ?_⟩
  · rw [pow_two]
    exact Nat.mul_dvd_mul (hd.trans div) (hk ▸ dvd_mul_left ..)
  · apply (ZMod.natCast_eq_zero_iff ..).1
    rw [hk]
    push_cast
    rw [eqd,eqe]
    ring

/-- At safe-prime shifts, every factor different from 0, 1 and -1
has order at least r=(s-1)/2. -/
theorem safe_prime_factors (p x s r q : ℕ) (hp : p.Prime) (hs : s.Prime)
    (hr : r.Prime) (sn : s<p) (shift : 4*x=p+s) (size : s=2*r+1)
    (fs : List ℕ) (div : q*fs.prod ∣ x) (len : r≤fs.length+1)
    (regular : ∀ u ∈ fs, (u:ZMod s)≠0 ∧ (u:ZMod s)≠1 ∧ (u:ZMod s)≠ -1)
    (neg : jacobiSym q s = -1) : ∃ y z, Sol p x y z := by
  let : Fact s.Prime := ⟨hs⟩
  have two := hr.two_le
  apply high_order_factors p x s r q hp hs (by omega) sn shift size fs div len _ neg
  intro u hu
  obtain ⟨nz,n1,nm⟩ := regular u hu
  have d := ZMod.orderOf_dvd_card_sub_one nz
  rw [show s-1=2*r by omega] at d
  obtain ⟨a,b,ha,hb,eq⟩ := exists_dvd_and_dvd_of_dvd_mul d
  rcases (Nat.dvd_prime hr).1 hb with one|whole
  · rw [one,mul_one] at eq
    have low : (u:ZMod s)^2=1 := orderOf_dvd_iff_pow_eq_one.mp (eq ▸ ha)
    exact False.elim ((sq_ne_one_iff.mpr ⟨n1,nm⟩) low)
  · have ap := Nat.pos_of_dvd_of_pos ha (by decide)
    rw [eq,whole]
    exact Nat.le_mul_of_pos_left _ ap

#print axioms high_order_factors
#print axioms safe_prime_factors
end ErdosStrausOrdered
