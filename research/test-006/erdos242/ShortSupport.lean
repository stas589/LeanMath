import TwoTargets

namespace ErdosStrausOrdered.ShortSupport

/-- A local certificate depending only on the indicated divisor residues. -/
def Witness (s m : ℕ) : Prop :=
  ∃ a b : ℕ, a ∣ m ∧ b ∣ m ∧ (s ∣ a+b ∨ s ∣ 1+4*a*b)

theorem divisor_witness (p x s : ℕ) (hp : p.Prime) (hs : 2<s) (sn : s<p)
    (shift : 4*x=p+s) : (∃ y z, Sol p x y z) ↔ Witness s x := by
  have up : IsUnit (p:ZMod s) := (ZMod.isUnit_iff_coprime ..).2
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) sn))
  have px : (4:ZMod s)*x=p := by
    have h := congrArg (Nat.cast : ℕ → ZMod s) shift
    simpa using h
  have ux : IsUnit (x:ZMod s) := isUnit_of_mul_isUnit_right (px ▸ up : IsUnit ((4:ZMod s)*x))
  rw [two_targets p x s hp hs sn shift]
  constructor
  · rintro ⟨d,hd,h⟩
    rw [pow_two] at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨k,eq⟩ := hb
    rcases h with h|h
    · refine ⟨a,k,ha,eq ▸ dvd_mul_left ..,Or.inl ?_⟩
      have ub : IsUnit (b:ZMod s) := by
        rw [eq,Nat.cast_mul] at ux
        exact isUnit_of_mul_isUnit_left ux
      apply (ZMod.natCast_eq_zero_iff ..).1
      apply ub.mul_left_cancel
      have t := (ZMod.natCast_eq_zero_iff ..).2 h
      rw [eq] at t
      push_cast at *
      linear_combination t
    · exact ⟨a,b,ha,⟨k,eq⟩,Or.inr (by simpa [Nat.mul_assoc] using h)⟩
  · rintro ⟨a,b,ha,hb,h|h⟩
    · obtain ⟨k,eq⟩ := hb
      refine ⟨a*k,?_,Or.inl ?_⟩
      · rw [pow_two]
        exact Nat.mul_dvd_mul ha (eq ▸ dvd_mul_left ..)
      · rw [eq]
        convert dvd_mul_of_dvd_left h k using 1; ring
    · exact ⟨a*b,pow_two x ▸ Nat.mul_dvd_mul ha hb,Or.inr (by simpa [Nat.mul_assoc] using h)⟩

private def residues (s : ℕ) [NeZero s] : List ℕ → Finset (ZMod s)
  | [] => {1}
  | q::fs => residues s fs ∪ (residues s fs).image ((q:ZMod s)*·)

private theorem spec (s : ℕ) [NeZero s] (fs : List ℕ) (pr : ∀ q ∈ fs, q.Prime)
    (a : ZMod s) : a ∈ residues s fs ↔ ∃ d : ℕ, d ∣ fs.prod ∧ (d:ZMod s)=a := by
  induction fs generalizing a with
  | nil => simp [residues,eq_comm]
  | cons q qs ih =>
    have prime := pr q (by simp)
    have ih := ih (fun r hr => pr r (by simp [hr]))
    simp only [residues,Finset.mem_union,Finset.mem_image,List.prod_cons]
    constructor
    · rintro (old|⟨b,hb,rfl⟩)
      · obtain ⟨d,hd,rfl⟩ := (ih _).1 old
        exact ⟨d,hd.trans (dvd_mul_left ..),rfl⟩
      · obtain ⟨d,hd,rfl⟩ := (ih _).1 hb
        exact ⟨q*d,Nat.mul_dvd_mul_left q hd,by simp⟩
    · rintro ⟨d,hd,rfl⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      rcases (Nat.dvd_prime prime).1 hu with rfl|rfl
      · left; simpa using (ih _).2 ⟨v,hv,rfl⟩
      · right; exact ⟨_,(ih _).2 ⟨v,hv,rfl⟩,by simp⟩

private def wins {s : ℕ} (A : Finset (ZMod s)) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a+b=0 ∨ 1+4*a*b=0

private theorem equivalent (s : ℕ) [NeZero s] (fs : List ℕ) (pr : ∀ q ∈ fs, q.Prime) :
    wins (residues s fs) ↔ Witness s fs.prod := by
  unfold wins Witness
  simp_rw [spec s fs pr]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,h⟩
    refine ⟨a,b,ha,hb,?_⟩
    simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using h
  · rintro ⟨a,b,ha,hb,h⟩
    exact ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,by
      simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using h⟩

private theorem unit_mem (s : ℕ) [NeZero s] (fs : List ℕ)
    (units : ∀ q ∈ fs, IsUnit (q:ZMod s)) (a : ZMod s) (h : a ∈ residues s fs) : IsUnit a := by
  induction fs generalizing a with
  | nil => simpa [residues] using (show IsUnit a from (Finset.mem_singleton.mp h) ▸ isUnit_one)
  | cons q fs ih =>
    rcases Finset.mem_union.mp h with old|new
    · exact ih (fun q h => units q (by simp [h])) a old
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp new
      exact (units q (by simp)).mul (ih (fun q h => units q (by simp [h])) b hb)

private theorem prod_dvd {us fs : List ℕ} (sub : us.Sublist fs) : us.prod ∣ fs.prod := by
  induction sub with
  | slnil => rfl
  | cons q t ih => exact ih.trans (dvd_mul_left ..)
  | cons_cons q t ih => exact Nat.mul_dvd_mul_left q ih

private theorem losing_small {s : ℕ} [NeZero s] (A : Finset (ZMod s)) (h : ¬wins A)
    (units : ∀ a ∈ A, IsUnit a) :
    2*A.card≤s.totient := by
  have dis : Disjoint A (A.image (-·)) := Finset.disjoint_left.mpr (by
    rintro a ha hb
    obtain ⟨b,bmem,rfl⟩ := Finset.mem_image.mp hb
    exact h ⟨_,ha,_,bmem,Or.inl (neg_add_cancel b)⟩)
  classical
  let U := (Finset.univ : Finset (ZMod s)ˣ).image (fun u : (ZMod s)ˣ => (u:ZMod s))
  have mem (a : ZMod s) (h : IsUnit a) : a ∈ U := by
    obtain ⟨u,rfl⟩ := h
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩
  have sub : A ∪ A.image (-·) ⊆ U := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · exact mem _ (units _ h)
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact mem _ (units _ hb).neg
  have card : U.card=s.totient := by
    simp [U,Finset.card_image_of_injective _ Units.val_injective,ZMod.card_units_eq_totient]
  have lim := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ neg_injective,card] at lim
  omega

private theorem compress (s : ℕ) [NeZero s] (fs : List ℕ) (units : ∀ q ∈ fs, IsUnit (q:ZMod s)) :
    (∃ us : List ℕ, us.Sublist fs ∧ 2*us.length≤s.totient ∧ wins (residues s us)) ∨
    (∃ us : List ℕ, us.Sublist fs ∧ us.length+1≤(residues s us).card ∧
      residues s us=residues s fs ∧ ¬ wins (residues s us)) := by
  induction fs with
  | nil =>
    by_cases h : wins (residues s [])
    · exact Or.inl ⟨[],.slnil,by simp,h⟩
    · exact Or.inr ⟨[],.slnil,by simp [residues],rfl,h⟩
  | cons q fs ih =>
    rcases ih (fun q h => units q (by simp [h])) with ⟨us,sub,b,w⟩|⟨us,sub,b,eq,h⟩
    · exact Or.inl ⟨us,sub.cons q,b,w⟩
    have same : residues s (q::us)=residues s (q::fs) := by simp only [residues,eq]
    by_cases unchanged : residues s us=residues s (q::us)
    · exact Or.inr ⟨us,sub.cons q,b,unchanged.trans same,h⟩
    have grows : (residues s us).card < (residues s (q::us)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,unchanged⟩)
    by_cases win : wins (residues s (q::us))
    · have small := losing_small _ h (unit_mem s us (fun q m => units q (List.mem_cons_of_mem _ (sub.subset m))))
      exact Or.inl ⟨q::us,sub.cons_cons q,by simp only [List.length_cons]; omega,win⟩
    · exact Or.inr ⟨q::us,sub.cons_cons q,by simp only [List.length_cons]; omega,same,win⟩

/-- At every admissible shift, a strict solution exists exactly when some
sublist of at most floor(totient(s)/2) prime factors of x carries a divisor witness. -/
theorem short_support (p x s : ℕ) (hp : p.Prime) (hs : 2<s) (sn : s<p)
    (shift : 4*x=p+s) (fs : List ℕ) (fac : fs.prod=x) (pr : ∀ q ∈ fs, q.Prime) :
    (∃ y z, Sol p x y z) ↔ ∃ us : List ℕ, us.Sublist fs ∧ 2*us.length≤s.totient ∧ Witness s us.prod := by
  let : NeZero s := ⟨by omega⟩
  rw [divisor_witness p x s hp hs sn shift,←fac]
  constructor
  · intro w
    have big := (equivalent s fs pr).2 w
    have up := (ZMod.isUnit_iff_coprime p s).2
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) sn))
    have px : (4:ZMod s)*x=p := by
      simpa using congrArg (Nat.cast : ℕ → ZMod s) shift
    have ux := isUnit_of_mul_isUnit_right (px ▸ up : IsUnit ((4:ZMod s)*x))
    have units (q : ℕ) (h : q ∈ fs) : IsUnit (q:ZMod s) := by
      obtain ⟨k,eq⟩ := List.dvd_prod h
      rw [←fac,eq,Nat.cast_mul] at ux
      exact isUnit_of_mul_isUnit_left ux
    rcases compress s fs units with ⟨us,sub,b,win⟩|⟨us,_,_,eq,h⟩
    · exact ⟨us,sub,b,(equivalent s us (fun q h => pr q (sub.subset h))).1 win⟩
    · exact False.elim (h (eq ▸ big))
  · rintro ⟨us,sub,_,a,b,ha,hb,h⟩
    have dvd := prod_dvd sub
    exact ⟨a,b,ha.trans dvd,hb.trans dvd,h⟩

#print axioms short_support
end ErdosStrausOrdered.ShortSupport
