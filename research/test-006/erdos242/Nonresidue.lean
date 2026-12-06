import OrderedFactors

namespace ErdosStrausOrdered

/-- Least quadratic nonresidue for primes 1 mod 4, with the elementary
square-root bound. Divide p by the least nonresidue to force a contradiction
if both quotient and remainder are smaller residues. -/
theorem least_nonresidue (p : ℕ) (hp : p.Prime) (pr : p%4=1) :
    ∃ q, q.Prime ∧ q^2≤p ∧ jacobiSym q p = -1 ∧
      ∀ a : ℕ, 0<a → a<q → jacobiSym a p=1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have ex : ∃ a : ℕ, a<p ∧ jacobiSym a p = -1 := by
    refine ⟨u.val,u.val_lt,?_⟩
    rw [←jacobiSym.legendreSym.to_jacobiSym,legendreSym]
    simpa using hu
  let q := Nat.find ex
  obtain ⟨qp,neg⟩ := Nat.find_spec ex
  change q<p at qp
  change jacobiSym q p = -1 at neg
  have two : 2≤q := by
    by_contra! h
    rcases (show q=0 ∨ q=1 by omega) with z|z
    · simp [z,jacobiSym.zero_left hp.one_lt] at neg
    · simp [z] at neg
  have small (a : ℕ) (ap : 0<a) (aq : a<q) : jacobiSym a p=1 := by
    have cp := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ap (by omega : a<p))).symm
    apply (jacobiSym.eq_one_or_neg_one (by simpa [Nat.Coprime] using cp)).resolve_right
    intro hn
    exact Nat.find_min ex aq ⟨by omega,hn⟩
  have prime : q.Prime := by
    by_contra h
    obtain ⟨a,b,ha,hb,eq⟩ := (Nat.not_prime_iff_exists_mul_eq two).1 h
    have prod : 0<a*b := by omega
    have ab : 0<a ∧ 0<b := by constructor <;> by_contra! h <;> simp [show _=0 from Nat.eq_zero_of_le_zero h] at prod
    rw [←eq,Nat.cast_mul,jacobiSym.mul_left,small a ab.1 ha,small b ab.2 hb] at neg
    omega
  refine ⟨q,prime,?_,neg,small⟩
  by_contra! h
  let k := p/q
  let r := p%q
  have kr : k<q := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [pow_two] using h)
  have kp : 0<k := Nat.div_pos (by omega) (by omega)
  have rq : r<q := Nat.mod_lt _ (by omega)
  have rp : 0<r := by
    by_contra! z
    have d := Nat.dvd_of_mod_eq_zero (show p%q=0 by omega)
    rcases (Nat.dvd_prime hp).1 d with e|e <;> omega
  have eq := Nat.mod_add_div p q
  change r+q*k=p at eq
  have mod : (q:ℤ)*k ≡ -(r:ℤ) [ZMOD p] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-1,?_⟩
    have eq' : (r:ℤ)+q*k=p := by exact_mod_cast eq
    linarith
  have bad := jacobiSym.mod_left' mod
  rw [jacobiSym.mul_left,neg,small k kp kr,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four pr,small r rp rq] at bad
  omega

/-- On every admissible shift of p=1 mod 8 the character of a prime
factor of x is exactly its quadratic character modulo p. -/
theorem shift_character (p s x q : ℕ) (pr : p%8=1) (shift : 4*x=p+s)
    (hq : q.Prime) (div : q ∣ x) : jacobiSym q s=jacobiSym q p := by
  have sr : s%4=3 := by omega
  have os : Odd s := Nat.odd_iff.mpr (by omega)
  have op : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨k,hk⟩ := div
  by_cases two : q=2
  · subst q
    have s8 : s%8=7 := by omega
    rw [show (↑(2:ℕ) : ℤ)=2 by rfl,jacobiSym.at_two os,jacobiSym.at_two op,
      ZMod.χ₈_nat_mod_eight,ZMod.χ₈_nat_mod_eight (n:=p),s8,pr]
    decide
  · have oq := hq.odd_of_ne_two two
    have mod : (-(s:ℤ)) ≡ (p:ℤ) [ZMOD q] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨4*k,?_⟩
      have off : (4:ℤ)*x=p+s := by exact_mod_cast shift
      have fact : (x:ℤ)=q*k := by exact_mod_cast hk
      nlinarith
    have h := jacobiSym.mod_left' mod
    rw [jacobiSym.neg _ oq,←jacobiSym.quadratic_reciprocity_one_mod_four
      (show p%4=1 by omega) oq] at *
    have oddmod := Nat.odd_iff.mp oq
    rcases (show q%4=1 ∨ q%4=3 by omega) with r|r
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four r os]
      simpa [ZMod.χ₄_nat_one_mod_four r] using h
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four r sr]
      simpa [ZMod.χ₄_nat_three_mod_four r] using h

/-- Every hard prime passes the necessary Jacobi test at some positive
shift less than four times its least nonresidue. -/
theorem attained_negative_shift (p : ℕ) (hp : p.Prime) (pr : p%8=1) :
    ∃ q x s : ℕ, q.Prime ∧ q^2≤p ∧ q ∣ x ∧ 4*x=p+s ∧ 0<s ∧ s<4*q ∧
      jacobiSym q s = -1 ∧
      ∀ t w r : ℕ, 4*w=p+t → r.Prime → r ∣ w → jacobiSym r t = -1 → q≤r := by
  obtain ⟨q,hq,bound,neg,small⟩ := least_nonresidue p hp (by omega)
  let d := 4*q
  let x := q*(p/d+1)
  let s := d-p%d
  have dp : 0<d := by dsimp [d]; have := hq.pos; omega
  have rem := Nat.mod_lt p dp
  have pos : 0<p%d := by
    by_contra! z
    have dd := Nat.dvd_of_mod_eq_zero (show p%d=0 by omega)
    have four : 4 ∣ p := (dvd_mul_right 4 q).trans dd
    omega
  have eq := Nat.mod_add_div p d
  have off : 4*x=p+s := by
    have e : 4*x=d*(p/d)+d := by dsimp [x,d]; ring
    dsimp [s]; omega
  exact ⟨q,x,s,hq,bound,dvd_mul_right ..,off,by dsimp [s]; omega,
    by change d-p%d<d; omega,(shift_character p s x q pr off hq (dvd_mul_right ..)).trans neg,
    fun t w r e hr hd j => by
      by_contra! h
      rw [shift_character p t w r pr e hr hd,small r hr.pos h] at j
      omega⟩

#print axioms least_nonresidue
#print axioms shift_character
#print axioms attained_negative_shift
end ErdosStrausOrdered
