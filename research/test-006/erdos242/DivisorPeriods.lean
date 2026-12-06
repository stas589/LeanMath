import ShortSupport

namespace ErdosStrausOrdered.DivisorPeriods

open scoped Classical
variable {G : Type*} [CommGroup G] [DecidableEq G]

def products : List G → Finset G
  | [] => {1}
  | g::gs => products gs ∪ (products gs).image (g*·)

def periods (A : Finset G) : Subgroup G where
  carrier := {g | ∀ x, g*x ∈ A ↔ x ∈ A}
  one_mem' := by simp
  mul_mem' {a b} ha hb x := by rw [mul_assoc,ha,hb]
  inv_mem' {a} ha x := by simpa using (ha (a⁻¹*x)).symm

def Avoids (S : Finset G) (n t : G) : Prop :=
  (∀ a ∈ S, n*a ∉ S) ∧ (∀ a ∈ S, ∀ b ∈ S, a*b≠t)

private theorem period_step (g r : G) (A : Finset G) (h : g ∈ periods A) :
    g ∈ periods (A ∪ A.image (r*·)) := by
  intro x
  simp only [Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (v|⟨b,hb,e⟩)
    · exact Or.inl ((h x).1 v)
    · refine Or.inr ⟨g⁻¹*b,?_,?_⟩
      · exact ((periods A).inv_mem h b).2 hb
      · calc
          _ = g⁻¹*(r*b) := by ac_rfl
          _ = _ := by rw [e]; group
  · rintro (v|⟨b,hb,rfl⟩)
    · exact Or.inl ((h x).2 v)
    · exact Or.inr ⟨g*b,(h b).2 hb,by ac_rfl⟩

private theorem fixed_of_unchanged (g : G) (A : Finset G)
    (same : A = A ∪ A.image (g*·)) : g ∈ periods A := by
  have sub : A.image (g*·) ⊆ A := fun x hx => same.symm ▸ (Finset.mem_union_right A hx)
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ (mul_right_injective g)])
  intro x
  constructor
  · intro h
    rw [←eq] at h
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h
    exact mul_left_cancel e ▸ hv
  · exact fun h => sub (Finset.mem_image_of_mem _ h)

/-- Every factor outside the final stabilizer increases the divisor set,
including repeated occurrences of the same factor. -/
theorem growth (gs : List G) :
    (gs.countP (fun g => decide (g ∉ periods (products gs))))+1 ≤ (products gs).card := by
  classical
  induction gs with
  | nil => simp [products]
  | cons g gs ih =>
    let A := products gs
    let B := products (g::gs)
    have sub : A ⊆ B := Finset.subset_union_left
    have old : gs.countP (fun r => decide (r ∉ periods B)) ≤
        gs.countP (fun r => decide (r ∉ periods A)) :=
      List.countP_mono_left (by
        intro r _ hr
        simp only [decide_eq_true_eq] at hr ⊢
        exact fun h => hr (period_step r g A h))
    change gs.countP (fun r => decide (r ∉ periods A))+1 ≤ A.card at ih
    change (g::gs).countP (fun r => decide (r ∉ periods B))+1 ≤ B.card
    rw [List.countP_cons]
    split
    · rename_i h
      have neg : g ∉ periods B := by simpa using h
      have ne : A≠B := fun e => neg (e ▸ fixed_of_unchanged g A e)
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
      omega
    · have := Finset.card_le_card sub
      omega

private theorem half [Fintype G] {S : Finset G} {n t : G} (h : Avoids S n t) :
    2*S.card≤Fintype.card G := by
  have dis : Disjoint S (S.image (n*·)) := Finset.disjoint_left.mpr (by
    intro x hx h'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h'
    exact h.1 a ha hx)
  have w := Finset.card_le_univ (S ∪ S.image (n*·))
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (mul_right_injective n)] at w
  omega

private theorem image_products {K : Type*} [CommGroup K] [DecidableEq K]
    (π : G →* K) (gs : List G) :
    products (gs.map π) = (products gs).image π := by
  induction gs with
  | nil => simp [products]
  | cons g gs ih =>
    simp only [List.map_cons,products,ih,Finset.image_union,Finset.image_image,Function.comp_def,map_mul]

omit [DecidableEq G] in
private theorem reflected (A : Finset G) (x : G) :
    let π := QuotientGroup.mk' (periods A)
    π x ∈ A.image π ↔ x ∈ A := by
  dsimp only
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hx
    have hg := QuotientGroup.eq_iff_div_mem.mp eq.symm
    have h := (hg y).2 hy
    simpa using h
  · exact Finset.mem_image_of_mem _

omit [DecidableEq G] in
private theorem quotient_aperiodic (A : Finset G) :
    let π := QuotientGroup.mk' (periods A)
    ∀ q ∈ periods (A.image π), q=1 := by
  intro π q hq
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (periods A) q
  apply (QuotientGroup.eq_one_iff _).2
  intro x
  exact (reflected A (g*x)).symm.trans ((by simpa only [map_mul] using hq (π x) : π (g*x) ∈ A.image π ↔ π x ∈ A.image π).trans (reflected A x))

omit [DecidableEq G] in
private theorem projected_avoid {A : Finset G} {n t : G} (h : Avoids A n t) :
    let π := QuotientGroup.mk' (periods A)
    Avoids (A.image π) (π n) (π t) := by
  intro π
  constructor
  · intro a ha hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact h.1 x hx ((reflected A _).1 ((map_mul π n x).symm ▸ hn))
  · intro a ha b hb eq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have e : π (t/x) = π y := by simpa [map_div,div_eq_iff_eq_mul,mul_comm] using eq.symm
    have mem := (reflected A (t/x)).1 (e.symm ▸ Finset.mem_image_of_mem π hy)
    exact h.2 x hx (t/x) mem (by simp)

/-- A finite certificate for failure: pass to a quotient, erase trivial
factors there, and at most half the quotient size minus one factors remain. -/
theorem finite_exception [Fintype G] (gs : List G) (n t : G) :
    Avoids (products gs) n t ↔ ∃ H : Subgroup G,
      let π := QuotientGroup.mk' H
      let ls := gs.map π
      Avoids (products ls) (π n) (π t) ∧
        2*(ls.countP (fun q => decide (q≠1))+1) ≤ Nat.card (G ⧸ H) := by
  classical
  constructor
  · intro h
    let A := products gs
    let H := periods A
    let π := QuotientGroup.mk' H
    let ls := gs.map π
    have im : products ls=A.image π := image_products π gs
    have av : Avoids (products ls) (π n) (π t) := im ▸ projected_avoid h
    refine ⟨H,av,?_⟩
    change 2*(ls.countP (fun q => decide (q≠1))+1) ≤ Nat.card (G ⧸ H)
    have count := growth ls
    have same : (fun q => decide (q ∉ periods (products ls))) = (fun q => decide (q≠1)) := by
      funext q
      rw [im]
      simp only [decide_eq_decide]
      exact not_congr ⟨quotient_aperiodic A q,fun h => h ▸ (periods _).one_mem⟩
    rw [same] at count
    have bound := half av
    rw [Nat.card_eq_fintype_card]
    omega
  · rintro ⟨H,av,_⟩
    let π := QuotientGroup.mk' H
    change Avoids (products (gs.map π)) (π n) (π t) at av
    rw [image_products] at av
    constructor
    · intro a ha hb
      exact av.1 (π a) (Finset.mem_image_of_mem π ha)
        ((map_mul π n a) ▸ Finset.mem_image_of_mem π hb)
    · intro a ha b hb eq
      exact av.2 _ (Finset.mem_image_of_mem π ha) _ (Finset.mem_image_of_mem π hb)
        (by rw [←map_mul,eq])

noncomputable def liftResidue (s r : ℕ) : (ZMod s)ˣ :=
  if h : IsUnit (r:ZMod s) then h.unit else 1

private theorem coe_lift {s r : ℕ} (h : IsUnit (r:ZMod s)) :
    ((liftResidue s r : (ZMod s)ˣ) : ZMod s)=r := by simp [liftResidue,h]

private theorem divisor_set (s : ℕ) (fs : List ℕ)
    (pr : ∀ q ∈ fs, q.Prime) (units : ∀ q ∈ fs, IsUnit (q:ZMod s)) (v : (ZMod s)ˣ) :
    v ∈ products (fs.map (liftResidue s)) ↔ ∃ d : ℕ, d ∣ fs.prod ∧ (d:ZMod s)=(v:ZMod s) := by
  induction fs generalizing v with
  | nil =>
    simp only [List.map_nil,products,Finset.mem_singleton,List.prod_nil,Nat.dvd_one]
    constructor
    · rintro rfl
      exact ⟨1,rfl,by simp⟩
    · rintro ⟨_,rfl,h⟩
      exact Units.ext (by simpa using h.symm)
  | cons q fs ih =>
    have qu := coe_lift (units q (by simp))
    have ih' := ih (fun r hr => pr r (by simp [hr])) (fun r hr => units r (by simp [hr]))
    simp only [List.map_cons,products,Finset.mem_union,Finset.mem_image,List.prod_cons]
    constructor
    · rintro (old|⟨u,hu,rfl⟩)
      · obtain ⟨d,hd,h⟩ := (ih' _).1 old
        exact ⟨d,hd.trans (dvd_mul_left ..),h⟩
      · obtain ⟨d,hd,h⟩ := (ih' _).1 hu
        exact ⟨q*d,Nat.mul_dvd_mul_left q hd,by simp [qu,h]⟩
    · rintro ⟨d,hd,eq⟩
      obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
      rcases (Nat.dvd_prime (pr q (by simp))).1 ha with rfl|rfl
      · exact Or.inl ((ih' _).2 ⟨b,hb,by simpa using eq⟩)
      · have produnit := eq.symm ▸ v.isUnit
        rw [Nat.cast_mul] at produnit
        have bu : IsUnit (b:ZMod s) := isUnit_of_mul_isUnit_right produnit
        exact Or.inr ⟨bu.unit,(ih' _).2 ⟨b,hb,bu.unit_spec.symm⟩,Units.ext
          (by simpa [qu] using eq)⟩

/-- Exact test at an actual prime input, with no bound on multiplicities of
factors in H. Both coefficient marks are taken in the quotient. -/
theorem fixed_failure (p x s : ℕ) (hp : p.Prime) (hs : 2<s) (sn : s<p)
    (sr : s%4=3) (shift : 4*x=p+s) :
    let G := (ZMod s)ˣ
    let gs := x.primeFactorsList.map (liftResidue s)
    (¬ ∃ y z, Sol p x y z) ↔ ∃ H : Subgroup G,
      let π := QuotientGroup.mk' H
      let ls := gs.map π
      Avoids (products ls) (π (-1)) (π (-(liftResidue s 4)⁻¹)) ∧
        2*(ls.countP (fun q => decide (q≠1))+1) ≤ Nat.card (G ⧸ H) := by
  classical
  let : NeZero s := ⟨by omega⟩
  let gs := x.primeFactorsList.map (liftResidue s)
  change _ ↔ ∃ H : Subgroup (ZMod s)ˣ, _
  rw [←finite_exception gs (-1) (-(liftResidue s 4)⁻¹)]
  rw [ShortSupport.divisor_witness p x s hp hs sn shift]
  have up : IsUnit (p:ZMod s) := (ZMod.isUnit_iff_coprime ..).2
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) sn))
  have px : (4:ZMod s)*x=p := by simpa using congrArg (Nat.cast : ℕ → ZMod s) shift
  have ux : IsUnit (x:ZMod s) := isUnit_of_mul_isUnit_right (px ▸ up : IsUnit ((4:ZMod s)*x))
  have four : IsUnit ((4:ℕ):ZMod s) := isUnit_of_mul_isUnit_left (px ▸ up : IsUnit ((4:ZMod s)*x))
  have xnz : x≠0 := by omega
  have ud (d : ℕ) (hd : d ∣ x) : IsUnit (d:ZMod s) := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.cast_mul] at ux
    exact isUnit_of_mul_isUnit_left ux
  have spec (v : (ZMod s)ˣ) : v ∈ products gs ↔ ∃ d : ℕ, d ∣ x ∧ (d:ZMod s)=(v:ZMod s) := by
    have := divisor_set s x.primeFactorsList (fun q h => Nat.prime_of_mem_primeFactorsList h)
      (fun q h => ud q (Nat.dvd_of_mem_primeFactorsList h)) v
    simpa [gs,Nat.prod_primeFactorsList xnz] using this
  have target (a b : (ZMod s)ˣ) : a*b = -(liftResidue s 4)⁻¹ ↔
      1+4*(a:ZMod s)*(b:ZMod s)=0 := by
    rw [← mul_left_inj (liftResidue s 4),← Units.val_inj]
    simp only [neg_mul,inv_mul_cancel,Units.val_mul,Units.val_neg,Units.val_one,coe_lift four]
    push_cast
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro no
    constructor
    · intro a ha hneg
      obtain ⟨i,hi,ei⟩ := (spec a).1 ha
      obtain ⟨j,hj,ej⟩ := (spec _).1 hneg
      apply no
      refine ⟨i,j,hi,hj,Or.inl ((ZMod.natCast_eq_zero_iff ..).1 ?_)⟩
      simp [ei,ej]
    · intro a ha b hb eq
      obtain ⟨i,hi,ei⟩ := (spec a).1 ha
      obtain ⟨j,hj,ej⟩ := (spec b).1 hb
      exact no ⟨i,j,hi,hj,Or.inr ((ZMod.natCast_eq_zero_iff ..).1
        (by simpa [ei,ej] using (target a b).1 eq))⟩
  · rintro h ⟨i,j,hi,hj,bad⟩
    let a := (ud i hi).unit
    let b := (ud j hj).unit
    have ha := (spec a).2 ⟨i,hi,(ud i hi).unit_spec.symm⟩
    have hb := (spec b).2 ⟨j,hj,(ud j hj).unit_spec.symm⟩
    rcases bad with bad|bad
    · have eq := (ZMod.natCast_eq_zero_iff ..).2 bad
      have e : (-1:(ZMod s)ˣ)*a=b := Units.ext (by
        change (-1:ZMod s)*i=j
        push_cast at eq
        linear_combination -eq)
      exact h.1 a ha (e.symm ▸ hb)
    · apply h.2 a ha b hb
      apply (target a b).2
      simpa [a,b] using (ZMod.natCast_eq_zero_iff ..).2 bad

#print axioms fixed_failure
#print axioms finite_exception
#print axioms growth
end ErdosStrausOrdered.DivisorPeriods
