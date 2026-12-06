import CharacterTest

namespace ErdosStrausOrdered.Ratios

/-- A primitive discriminant -s norm obstructs the single shift s.
Coordinates may be negative. -/
theorem norm_obstruction (p s a f : ℕ) (u v : ℤ)
    (hp : p.Prime) (pr : p%8=1) (sp : s<p)
    (seed : s+1=4*a) (shift : 4*(a*f)=p+s)
    (norm : (f:ℤ)=u^2+u*v+a*v^2) (uv : IsCoprime u v) :
    ¬ ∃ y z, Sol p (a*f) y z := by
  rintro ⟨y,z,sol⟩
  obtain ⟨q,hq,d,neg⟩ := necessary_nonresidue p _ _ _ _ hp pr sp shift sol
  rcases hq.eq_two_or_odd with rfl|qo
  · rw [show (↑(2:ℕ):ℤ)=2 by rfl,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_mod_eight,pr] at neg
    exact (by decide : ¬ ZMod.χ₈ 1 = -1) neg
  let : Fact q.Prime := ⟨hq⟩
  have pq : (p : ZMod q) ≠ 0 := by
    intro zq
    have dd := (ZMod.natCast_eq_zero_iff ..).1 zq
    rcases (Nat.dvd_prime hp).1 dd with h|h
    · exact hq.ne_one h
    · have lo := Nat.le_of_dvd sol.1 d
      omega
  have mod := congrArg (Nat.cast : ℕ → ZMod q) shift
  have seeds := congrArg (Nat.cast : ℕ → ZMod q) seed
  push_cast at mod seeds
  have sq : IsSquare (p : ZMod q) := by
    rcases hq.dvd_mul.mp d with da|df
    · have az := (ZMod.natCast_eq_zero_iff ..).2 da
      rw [az] at mod seeds
      exact ⟨1,by linear_combination mod.symm - seeds⟩
    · have fz := (ZMod.natCast_eq_zero_iff ..).2 df
      rw [fz] at mod
      have n := congrArg (Int.cast : ℤ → ZMod q) norm
      push_cast at n
      rw [fz] at n
      have nz : (v:ZMod q)≠0 := by
        intro vz
        have uz : (u:ZMod q)^2=0 := by simpa [vz] using n.symm
        obtain ⟨c,e,h⟩ := uv
        have h' := congrArg (Int.cast : ℤ → ZMod q) h
        push_cast at h'
        have uzero : (u:ZMod q)=0 := by simpa using uz
        simp [vz,uzero] at h'
      refine ⟨(2*u+v)/(v:ZMod q),?_⟩
      field_simp
      linear_combination (v:ZMod q)^2 * mod.symm - (v:ZMod q)^2 * seeds - 4*n.symm
  have pos := (legendreSym.eq_one_iff q (a:=(p:ℤ)) (by simpa using pq)).2 (by simpa using sq)
  rw [jacobiSym.legendreSym.to_jacobiSym] at pos
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr qo) (by omega : p%4=1)] at neg
  omega

private theorem rejected (p x : ℕ) (fs : List ℕ) (hp : p.Prime)
    (ps : ∀ q ∈ fs, q.Prime) (test : Certificates.rejects p x fs fs = true) :
    ¬ ∃ y z, Sol p x y z := by
  rintro ⟨y,z,h⟩
  obtain ⟨xp,xy,yz,eq⟩ := h
  exact Certificates.rejects_sound p x fs fs hp ps test y z (by omega) (by omega) eq

/-- At p=2689 the first successful shift is composite, and even the
next admissible shift fails. The first prime success is 23. -/
theorem composite_first :
    (∃ y z, Sol 2689 676 y z) ∧ (∃ y z, Sol 2689 678 y z) ∧
    ∀ x y z, Sol 2689 x y z → x<678 → x=676 := by
  have hp : Nat.Prime 2689 := by norm_num
  refine ⟨(two_targets 2689 676 15 hp (by decide) (by decide) rfl).2
    ⟨26,by decide,Or.inr (by decide)⟩,
    (two_targets 2689 678 23 hp (by decide) (by decide) rfl).2
    ⟨12,by decide,Or.inl (by decide)⟩,?_⟩
  intro x y z sol small
  have low : 2689<4*x := by
    have xp := sol.1
    have yp := sol.2.1
    have zp := sol.2.2.1
    have y_pos : 0<y := by omega
    have z_pos : 0<z := by omega
    have f := sol.2.2.2
    have hh : (1:ℚ)/x<4/2689 := by
      have h : (0:ℚ)<1/y+1/z := by positivity
      linarith
    have := (div_lt_div_iff₀ (by exact_mod_cast xp) (by norm_num : (0:ℚ)<2689)).1 hh
    exact_mod_cast (by linarith : (2689:ℚ)<4*x)
  have cases : x=673 ∨ x=674 ∨ x=675 ∨ x=676 ∨ x=677 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact False.elim (rejected _ _ [673] hp (by simp; norm_num) (by decide) ⟨y,z,sol⟩)
  · exact False.elim (rejected _ _ [2,337] hp (by simp; norm_num) (by decide) ⟨y,z,sol⟩)
  · exact False.elim (rejected _ _ [3,3,3,5,5] hp (by simp; norm_num) (by decide) ⟨y,z,sol⟩)
  · rfl
  · exact False.elim (rejected _ _ [677] hp (by simp; norm_num) (by decide) ⟨y,z,sol⟩)

#print axioms composite_first
#print axioms norm_obstruction
end ErdosStrausOrdered.Ratios
