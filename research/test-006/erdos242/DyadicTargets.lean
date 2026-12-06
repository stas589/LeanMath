import ShortSupport
import CharacterTest

namespace ErdosStrausOrdered.Dyadic

/-- A finite test for a nonresidue paired with a power of two.
The two alternatives allow two divisors of 2^k*q with only one
appearance of q between them. -/
def Hit (s k : ℕ) (r : ZMod s) : Prop :=
  ∃ i j : Fin (k+1),
    (2:ZMod s)^i.val + 2^j.val*r=0 ∨
    1+4*2^i.val*(2^j.val*r)=0

private instance (s k : ℕ) (r : ZMod s) : Decidable (Hit s k r) := by
  unfold Hit
  infer_instance

private theorem shifted {s : ℕ} (u : IsUnit (2:ZMod s)) (r : ZMod s)
    (a b M : ℕ) (bm : b≤M) :
    (2:ZMod s)^a+2^b*r=0 ↔ 2^M*r = -(2^(a+(M-b))) := by
  let d := M-b
  have E : M=b+d := by dsimp [d]; omega
  change _ ↔ 2^M*r= -(2^(a+d))
  rw [E,pow_add,pow_add]
  constructor
  · intro h
    linear_combination (2:ZMod s)^d*h
  · intro h
    apply (u.pow d).mul_left_cancel
    linear_combination h

/-- The two divisor targets select one consecutive segment of the powers
of two. Its length is exactly 3*k+3 before reduction modulo the order. -/
theorem hit_iff_segment {s k : ℕ} (u : IsUnit (2:ZMod s)) (kp : 0<k) (r : ZMod s) :
    Hit s k r ↔ ∃ e : ℕ, e≤3*k+2 ∧ (2:ZMod s)^(2*k+2)*r= -(2^e) := by
  let M := 2*k+2
  have first (i j : Fin (k+1)) :
      (2:ZMod s)^i.val+2^j.val*r=0 ↔ 2^M*r= -(2^(i.val+(M-j.val))) :=
    shifted u r _ _ _ (by have := j.isLt; dsimp [M]; omega)
  have second (i j : Fin (k+1)) :
      1+4*2^i.val*(2^j.val*r)=0 ↔ (2:ZMod s)^M*r= -(2^(M-(i.val+j.val+2))) := by
    have H := shifted u r 0 (i.val+j.val+2) M (by have := i.isLt; have := j.isLt; dsimp [M]; omega)
    simp only [pow_zero,zero_add] at H
    rw [←H,pow_add,pow_add]
    ring_nf
  constructor
  · rintro ⟨i,j,h|h⟩
    · exact ⟨_,by have := i.isLt; dsimp [M]; omega,(first i j).1 h⟩
    · exact ⟨_,by dsimp [M]; omega,(second i j).1 h⟩
  · rintro ⟨e,he,h⟩
    change 2^M*r= -(2^e) at h
    by_cases small : e≤2*k
    · let i : Fin (k+1) := ⟨min k (2*k-e),by omega⟩
      let j : Fin (k+1) := ⟨2*k-e-i.val,by dsimp [i]; omega⟩
      refine ⟨i,j,Or.inr ((second i j).2 ?_)⟩
      have ex : M-(i.val+j.val+2)=e := by dsimp [i,j,M]; omega
      rwa [ex]
    · let i : Fin (k+1) := ⟨e-M,by dsimp [M]; omega⟩
      let j : Fin (k+1) := ⟨M-e,by dsimp [M]; omega⟩
      refine ⟨i,j,Or.inl ((first i j).2 ?_)⟩
      have ex : i.val+(M-j.val)=e := by dsimp [i,j,M]; omega
      rwa [ex]

private theorem hit_witness (x s k q : ℕ) (div : 2^k*q ∣ x) (h : Hit s k q) :
    ShortSupport.Witness s x := by
  obtain ⟨i,j,h⟩ := h
  have di : 2^i.val ∣ x :=
    (pow_dvd_pow _ (by have := i.isLt; omega : i.val≤k)).trans ((dvd_mul_right ..).trans div)
  have dj : 2^j.val*q ∣ x :=
    (Nat.mul_dvd_mul (pow_dvd_pow _ (by have := j.isLt; omega : j.val≤k)) (dvd_refl q)).trans div
  refine ⟨_,_,di,dj,?_⟩
  simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one] using h

theorem hit_suffices (p x s k q : ℕ) (hp : p.Prime) (hs : 2<s)
    (sn : s<p) (shift : 4*x=p+s) (div : 2^k*q ∣ x) (h : Hit s k q) :
    ∃ y z, Sol p x y z :=
  (ShortSupport.divisor_witness p x s hp hs sn shift).2 (hit_witness x s k q div h)

private theorem shape (k q a : ℕ) (pr : q.Prime) (dvd : a ∣ 2^k*q) :
    ∃ i : Fin (k+1), a=2^i.val ∨ a=2^i.val*q := by
  obtain ⟨b,c,hb,hc,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hb
  refine ⟨⟨i,by omega⟩,?_⟩
  rcases (Nat.dvd_prime pr).1 hc with rfl|rfl
  · exact Or.inl (by simpa using eq)
  · exact Or.inr eq

private theorem opposite (s a b : ℕ) (sr : s%4=3)
    (two : jacobiSym 2 s=1)
    (ha : jacobiSym a s=1 ∨ jacobiSym a s= -1) (same : jacobiSym a s=jacobiSym b s)
    (h : s ∣ a+b ∨ s ∣ 1+4*a*b) : False := by
  have os := Nat.odd_iff.mpr (show s%2=1 by omega)
  rcases h with ⟨t,ht⟩|⟨t,ht⟩
  · have eq : (a:ℤ) ≡ -(b:ℤ) [ZMOD s] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(t:ℤ),?_⟩
      have hh : (a:ℤ)+b=s*t := by exact_mod_cast ht
      linarith
    have e := jacobiSym.mod_left' eq
    rw [jacobiSym.neg _ os,ZMod.χ₄_nat_three_mod_four sr] at e
    omega
  · have eq : (4:ℤ)*a*b ≡ -1 [ZMOD s] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-(t:ℤ),?_⟩
      have hh : 1+4*(a:ℤ)*b=s*t := by exact_mod_cast ht
      linarith
    have e := jacobiSym.mod_left' eq
    have four : jacobiSym 4 s=1 := by
      rw [show (4:ℤ)=2*2 by decide,jacobiSym.mul_left,two]; decide
    rw [jacobiSym.mul_left,jacobiSym.mul_left,four,one_mul,jacobiSym.at_neg_one os,
      ZMod.χ₄_nat_three_mod_four sr,←same] at e
    rcases ha with h|h <;> simp [h] at e

/-- The test is exact on the specified prime-power product. Extra
factors in a larger first denominator can furnish additional witnesses. -/
theorem witness_iff_hit (s k q : ℕ) (sr : s%4=3) (two : jacobiSym 2 s=1)
    (pr : q.Prime) (neg : jacobiSym q s= -1) :
    ShortSupport.Witness s (2^k*q) ↔ Hit s k q := by
  refine ⟨?_,hit_witness _ _ _ _ dvd_rfl⟩
  rintro ⟨a,b,da,db,H⟩
  have J (i : ℕ) : jacobiSym ((2^i:ℕ):ℤ) s=1 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,jacobiSym.pow_left,two,one_pow]
  have K (i : ℕ) : jacobiSym ((2^i*q:ℕ):ℤ) s= -1 := by
    rw [Nat.cast_mul,jacobiSym.mul_left,J,neg,one_mul]
  have mixed (i j : Fin (k+1)) (h : s ∣ 2^i.val+(2^j.val*q) ∨ s ∣ 1+4*2^i.val*(2^j.val*q)) :
      Hit s k q := by
    refine ⟨i,j,?_⟩
    simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one] using h
  obtain ⟨i,rfl|rfl⟩ := shape k q a pr da <;> obtain ⟨j,rfl|rfl⟩ := shape k q b pr db
  · exact (opposite _ _ _ sr two (Or.inl (J _)) ((J _).trans (J _).symm) H).elim
  · exact mixed i j H
  · apply mixed j i
    simpa only [Nat.add_comm (2^i.val*q) _,Nat.mul_right_comm 4 (2^i.val*q) _] using H
  · exact (opposite _ _ _ sr two (Or.inr (K _)) ((K _).trans (K _).symm) H).elim

/-- Tabulating the negative residues for a prescribed shift yields an
equivalence if every negative residue passes the finite test. -/
theorem classified (p x s k : ℕ) (hp : p.Prime) (pr : p%8=1) (hs : 2<s)
    (sn : s<p) (shift : 4*x=p+s) (dk : 2^k ∣ x)
    (two : jacobiSym 2 s=1)
    (all : ∀ a : Fin s, jacobiSym (a.val:ℤ) s = -1 → Hit s k a.val) :
    (∃ y z, Sol p x y z) ↔ ∃ q, q.Prime ∧ q ∣ x ∧ jacobiSym q s = -1 := by
  constructor
  · rintro ⟨y,z,sol⟩
    obtain ⟨q,hq,d,neg⟩ := necessary_nonresidue p x y z s hp pr sn shift sol
    exact ⟨q,hq,d,(shift_character p s x q pr shift hq d).trans neg⟩
  · rintro ⟨q,hq,d,neg⟩
    have ne : q≠2 := by rintro rfl; norm_num at neg; omega
    have cp : (2^k).Coprime q := ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun z => ne (((Nat.dvd_prime hq).1 z).resolve_left (by decide)).symm)).pow_left k)
    apply hit_suffices p x s k q hp hs sn shift (cp.mul_dvd_of_dvd_of_dvd dk d)
    let a : Fin s := ⟨q%s,Nat.mod_lt _ (by omega)⟩
    have m : (a.val:ℤ) ≡ (q:ℤ) [ZMOD s] := by
      exact_mod_cast (Nat.mod_modEq q s)
    have h := all a ((jacobiSym.mod_left' m).trans neg)
    have eq : (a.val:ZMod s)=(q:ZMod s) := (ZMod.natCast_eq_natCast_iff ..).2 (Nat.mod_modEq ..)
    rwa [eq] at h

theorem offset_fifteen (p x : ℕ) (hp : p.Prime) (pr : p%8=1) (big : 15<p)
    (shift : 4*x=p+15) :
    (∃ y z, Sol p x y z) ↔ ∃ q, q.Prime ∧ q ∣ x ∧ jacobiSym q 15 = -1 := by
  apply classified p x 15 1 hp pr (by decide) big shift (by omega) (by norm_num)
  intro a
  fin_cases a <;> norm_num <;> decide

theorem offset_twenty_three (p x : ℕ) (hp : p.Prime) (pr : p%32=9) (big : 23<p)
    (shift : 4*x=p+23) :
    (∃ y z, Sol p x y z) ↔ ∃ q, q.Prime ∧ q ∣ x ∧ jacobiSym q 23 = -1 := by
  apply classified p x 23 3 hp (by omega) (by decide) big shift (by omega) (by norm_num)
  intro a
  fin_cases a <;> norm_num <;> decide

#print axioms witness_iff_hit
#print axioms hit_iff_segment
#print axioms offset_fifteen
#print axioms offset_twenty_three
end ErdosStrausOrdered.Dyadic
