import PrimeWindows

namespace ErdosStrausOrdered.PrimeWindows

def AtShift (p s : ℕ) : Prop := ∃ x y z, 4*x=p+s ∧ Sol p x y z

/-- Refine a reduced progression contained in 1 mod 4 to force any
finite list of admissible offsets, with independent strict witnesses. -/
theorem refine_shifts (S : List ℕ) (admissible : ∀ s ∈ S, s%4=3)
    (M a : ℕ) (pos : 0<M) (four : 4 ∣ M) (one : a ≡ 1 [MOD 4])
    (cop : a.Coprime M) :
    ∃ N b : ℕ, 0<N ∧ b.Coprime N ∧ ∀ p : ℕ, p ≡ b [MOD N] →
      p ≡ a [MOD M] ∧ ∀ s ∈ S, s<p → AtShift p s := by
  induction S generalizing M a with
  | nil => exact ⟨M,a,pos,cop,fun _ h => ⟨h,by simp⟩⟩
  | cons s S ih =>
    have sr := admissible s (by simp)
    obtain ⟨j,jbig,jp,jm⟩ := Nat.forall_exists_prime_gt_and_zmodEq (M+s+4)
      (q:=s) (a:=-1) (by omega) ⟨-1,0,by ring⟩
    have js : s ∣ 1+j := by
      obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp jm
      exact_mod_cast (show (s:ℤ) ∣ 1+(j:ℤ) from ⟨-k,by linarith⟩)
    have cj : M.Coprime j := (jp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt pos (by omega))).symm
    obtain ⟨r,rm,rj⟩ := Nat.chineseRemainder cj a (j-s)
    have rcp : r.Coprime (M*j) := by
      apply Nat.Coprime.mul_right
      · exact rm.gcd_eq.trans cop
      · apply (jp.coprime_iff_not_dvd.mpr _).symm
        intro h
        have h0 := Nat.modEq_zero_iff_dvd.mpr h
        have h1 := Nat.modEq_zero_iff_dvd.mp (rj.symm.trans h0)
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h1
    have rr := (rm.of_dvd four).trans one
    obtain ⟨N,b,npos,bc,all⟩ := ih (fun v hv => admissible v (by simp [hv]))
      (M*j) r (Nat.mul_pos pos jp.pos) (four.trans (dvd_mul_right _ _)) rr rcp
    refine ⟨N,b,npos,bc,?_⟩
    intro p hp
    obtain ⟨pr,tail⟩ := all p hp
    have pm := (pr.of_dvd (dvd_mul_right M j)).trans rm
    refine ⟨pm,?_⟩
    intro v hv vp
    rcases List.mem_cons.mp hv with h|h
    · subst v
      have pf := (pm.of_dvd four).trans one
      change p%4=1%4 at pf
      have fd : 4 ∣ p+s := by omega
      have pj := (pr.of_dvd (dvd_mul_left j M)).trans rj
      have jsmod := pj.add_right s
      rw [Nat.sub_add_cancel (by omega : s≤j)] at jsmod
      have jd := Nat.modEq_zero_iff_dvd.mp (jsmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl j)))
      have c4 : Nat.Coprime 4 j := cj.coprime_dvd_left four
      obtain ⟨m,hm⟩ := c4.mul_dvd_of_dvd_of_dvd fd jd
      obtain ⟨t,ht⟩ := js
      have mp : 0<m := by by_contra! h; simp [show m=0 by omega] at hm; omega
      have tp : 0<t := by by_contra! h; simp [show t=0 by omega] at ht
      have shift : 4*(m*1*j)=p+s := by rw [hm]; ring
      exact ⟨_,_,_,shift,pair_construction p s m 1 j t mp (by decide)
        (by omega) tp vp shift ht⟩
    · exact tail _ h vp

theorem simultaneous_prime_window (B K T : ℕ) :
    ∃ p, p.Prime ∧ T<p ∧
      (∀ s ≤ B, s%4=3 → AtShift p s) ∧
      ∀ s x y z, 0<s → s≤B → 4*x=p+s → Sol p x y z →
        ∃ q, q.Prime ∧ K<q ∧ q ∣ x ∧ jacobiSym q s = -1 := by
  let S := (List.range (B+1)).filter (fun s => s%4=3)
  have mem (s : ℕ) : s ∈ S ↔ s≤B ∧ s%4=3 := by simp [S]
  obtain ⟨N,b,pos,bc,all⟩ := refine_shifts S (fun s hs => ((mem s).1 hs).2)
    (level B K) 1 (by unfold level; positivity)
    (by unfold level; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _) (by rfl) (by simp)
  obtain ⟨p,big,prime,h⟩ := Nat.forall_exists_prime_gt_and_modEq (T+B) (by omega) bc
  obtain ⟨pm,w⟩ := all p h
  exact ⟨p,prime,by omega,fun s hb hs => w s ((mem s).2 ⟨hb,hs⟩) (by omega),
    large_factor_for_progression B K p prime pm⟩

#print axioms refine_shifts
#print axioms simultaneous_prime_window
end ErdosStrausOrdered.PrimeWindows
