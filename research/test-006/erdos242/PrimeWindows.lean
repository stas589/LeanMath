import OrderedFactors

/-! A conditional prime-input obstruction. A hypothesis about simultaneous
primality is explicitly quantified. No prime tuple conjecture is an axiom. -/
namespace ErdosStrausOrdered.PrimeWindows

private theorem seed_char (a s q : ℕ) (seed : s+1=4*a)
    (prime : q.Prime) (div : q ∣ a) : jacobiSym q s=1 := by
  obtain ⟨k,hk⟩ := div
  have smod : s%4=3 := by omega
  have oddS : Odd s := Nat.odd_iff.mpr (by omega)
  by_cases two : q=2
  · subst q
    have r : s%8=7 := by omega
    rw [show (↑(2:ℕ) : ℤ)=2 by rfl,jacobiSym.at_two oddS,ZMod.χ₈_nat_mod_eight,r]
    decide
  · have oddQ := prime.odd_of_ne_two two
    have eqmod : (-(s:ℤ)) ≡ 1 [ZMOD q] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨4*k,?_⟩
      have seed' : (s:ℤ)+1=4*a := by exact_mod_cast seed
      have hk' : (a:ℤ)=q*k := by exact_mod_cast hk
      nlinarith
    have good := (jacobiSym.mod_left' eqmod).trans (jacobiSym.one_left q)
    rw [jacobiSym.neg _ oddQ] at good
    have oddmod := Nat.odd_iff.mp oddQ
    rcases (show q%4=1 ∨ q%4=3 by omega) with rq|rq
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four rq oddS]
      simpa [ZMod.χ₄_nat_one_mod_four rq] using good
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four rq smod]
      simpa [ZMod.χ₄_nat_three_mod_four rq] using good

private theorem char_from_prime_support (s b : ℕ) (pos : 0<b)
    (support : ∀ q, q.Prime → q ∣ b → jacobiSym q s=1) :
    jacobiSym b s=1 := by
  induction b using induction_on_primes with
  | zero => omega
  | one => exact jacobiSym.one_left _
  | prime_mul p a hp ih =>
    rw [Nat.cast_mul,jacobiSym.mul_left,support p hp (dvd_mul_right _ _),one_mul]
    apply ih (by by_contra! h; simp [show a=0 by omega] at pos)
    exact fun q hq hqa => support q hq (hqa.trans (dvd_mul_left _ _))

/-- The extra factor r may be composite. If its whole prime support
has positive character, the shift is impossible. -/
theorem cofactor_obstruction (p a r s : ℕ) (hp : p.Prime) (rpos : 0<r)
    (support : ∀ q, q.Prime → q ∣ r → jacobiSym q s=1)
    (seed : s+1=4*a) (shift : 4*(a*r)=p+s) (one : r ≡ 1 [MOD s]) :
    ¬ ∃ y z, Sol p (a*r) y z := by
  have hs : s%4=3 := by omega
  have apos : 0<a := by omega
  have ppos := hp.pos
  have xo := Nat.mul_pos apos rpos
  have pm : p ≡ 1 [MOD s] := by
    have h := one.mul_left (4*a)
    rw [Nat.mul_one, mul_assoc,shift,←seed] at h
    simpa [Nat.ModEq,Nat.add_mod] using h
  have jo {v : ℕ} (h : v ≡ 1 [MOD s]) : jacobiSym v s=1 := by
    have h' : (v:ℤ) ≡ 1 [ZMOD s] := by exact_mod_cast (Int.natCast_modEq_iff.mpr h)
    exact (jacobiSym.mod_left' h').trans (jacobiSym.one_left s)
  let b := p*(a*r)
  have chars (q : ℕ) (hq : q.Prime) (hd : q ∣ b) : jacobiSym q s=1 := by
    rcases hq.dvd_mul.mp hd with d|d
    · have eq := (Nat.dvd_prime hp).1 d
      rcases eq with e|e
      · exact False.elim (hq.ne_one e)
      · exact e ▸ jo pm
    rcases hq.dvd_mul.mp d with h|h
    · exact seed_char a s q seed hq h
    · exact support q hq h
  have bp : 0<b := Nat.mul_pos ppos xo
  have gb := char_from_prime_support s b bp chars
  intro sol
  obtain ⟨d,e,prod,_,_,dvd,_⟩ := (fixed_first p (a*r) s ppos xo (by omega) shift).1 sol
  change d*e=b^2 at prod
  change s ∣ b+d at dvd
  have dp : 0<d := by
    by_contra! hh
    rw [show d=0 by omega, zero_mul] at prod
    have := pow_pos bp 2
    omega
  have gd := char_from_prime_support s d dp (fun q hq hqd =>
    chars q hq (hq.dvd_of_dvd_pow (n:=2) (hqd.trans ⟨e,prod.symm⟩)))
  have eqmod : (d:ℤ) ≡ -(b:ℤ) [ZMOD s] := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨k,hk⟩ := dvd
    refine ⟨-(k:ℤ),?_⟩
    have hk' : (b:ℤ)+d=(s:ℤ)*k := by exact_mod_cast hk
    linarith
  have mismatch := jacobiSym.mod_left' eqmod
  rw [gd,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four hs,gb] at mismatch
  omega

theorem prime_pair_obstruction (p a r s : ℕ) (hp : p.Prime) (hr : r.Prime)
    (seed : s+1=4*a) (shift : 4*(a*r)=p+s) (one : r ≡ 1 [MOD s]) :
    ¬ ∃ y z, Sol p (a*r) y z := by
  apply cofactor_obstruction p a r s hp hr.pos _ seed shift one
  intro q hq div
  rcases (Nat.dvd_prime hr).1 div with h|h
  · exact False.elim (hq.ne_one h)
  · subst q
    have eqmod : (r:ℤ) ≡ 1 [ZMOD s] := by exact_mod_cast (Int.natCast_modEq_iff.mpr one)
    exact (jacobiSym.mod_left' eqmod).trans (jacobiSym.one_left s)

/-- An admissible special case of Dickson's conjecture: for any finite
collection of positive slopes, all 1+c*t can be simultaneously prime for
arbitrarily large t. At t=0 every form is 1, so admissibility is automatic. -/
def UnitInterceptDickson : Prop :=
  ∀ C T : ℕ, ∃ t : ℕ, T<t ∧ ∀ c : ℕ, 0<c → c≤C → (1+c*t).Prime

/-- Conditional only. Every finite window misses arbitrarily large prime
inputs under the unit-intercept case of Dickson. -/
theorem dickson_prime_window (D : UnitInterceptDickson) (B T : ℕ) :
    ∃ p : ℕ, p.Prime ∧ T<p ∧ ∀ x y z, Sol p x y z → p+B<4*x := by
  let F := (B+1).factorial
  let M := 4*F*F
  have fpos : 0<F := Nat.factorial_pos _
  have mpos : 0<M := by dsimp [M]; positivity
  obtain ⟨t,tbig,allPrime⟩ := D M T
  let p := 1+M*t
  have hp : p.Prime := allPrime M mpos le_rfl
  have bound := Nat.mul_le_mul_right t mpos
  refine ⟨p,hp,by dsimp [p]; omega,?_⟩
  intro x y z sol
  by_contra! small
  obtain ⟨hx,xy,yz,frac⟩ := sol
  have npos := hp.pos
  have hy : 0<y := by omega
  have hz : 0<z := by omega
  have lower : p<4*x := by
    by_contra! h
    have low := Nat.mul_le_mul_right (y*z) h
    have positive := Nat.mul_pos (Nat.mul_pos npos hx) hy
    field_simp at frac
    norm_cast at frac
    nlinarith
  let s := 4*x-p
  have spos : 0<s := by dsimp [s]; omega
  have off : p+s=4*x := by dsimp [s]; omega
  have sr : s%4=3 := by
    have pm : p%4=1 := by dsimp [p,M]; rw [show 4*F*F*t=4*(F*F*t) by ring]; omega
    omega
  let a := (s+1)/4
  have seed : s+1=4*a := by dsimp [a]; omega
  obtain ⟨f,hf⟩ := Nat.dvd_factorial (Nat.succ_pos s) (show s+1≤B+1 by omega)
  obtain ⟨g,hg⟩ := Nat.dvd_factorial spos (show s≤B+1 by omega)
  change F=(s+1)*f at hf
  change F=s*g at hg
  let c := 4*f*F
  have mc : M=(s+1)*c := by
    dsimp [M,c]
    nth_rw 1 [hf]
    ring
  have cp : 0<c := by by_contra! h; simp [show c=0 by omega] at mc; omega
  have cm : c≤M := by rw [mc]; exact Nat.le_mul_of_pos_left c (by omega)
  let r := 1+c*t
  have rp : r.Prime := allPrime c cp cm
  have rx : x=a*r := by
    dsimp [p] at off
    dsimp [r]
    nlinarith [congrArg (fun w : ℕ => w*t) mc,congrArg (fun w : ℕ => w*(c*t)) seed]
  have rone : r ≡ 1 [MOD s] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-(4*(f:ℤ)*g*t),?_⟩
    dsimp [r,c]
    have hh : (F:ℤ)=s*g := by exact_mod_cast hg
    rw [hh]
    ring
  apply prime_pair_obstruction p a r s hp rp seed (by rw [←rx]; omega) rone
  exact ⟨y,z,rx ▸ And.intro hx ⟨xy,yz,frac⟩⟩

/-- For every positive modulus we can choose arbitrarily large prime
denominators equal to 1 modulo it with an explicitly constructed solution. -/
theorem solvable_prime_in_progression (k T : ℕ) (kpos : 0<k) :
    ∃ p, p.Prime ∧ T<p ∧ p ≡ 1 [MOD k] ∧ ∃ x y z, Sol p x y z := by
  let L := 4*k-1
  have hL : L+1=4*k := by dsimp [L]; omega
  have eL : (L:ℤ)+1=4*k := by exact_mod_cast hL
  have Lpos : 1<L := by omega
  have inv : IsCoprime (1-20*(k:ℤ)) ((k*L:ℕ):ℤ) := by
    refine ⟨1-5*(k:ℤ),-25,?_⟩
    push_cast
    nlinarith [congrArg (fun w : ℤ => w*k) eL]
  obtain ⟨p,hi,hp,cong⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (T+8+L) (Nat.ne_of_gt (Nat.mul_pos kpos (by omega : 0<L))) inv
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp cong
  push_cast at hw
  have one : p ≡ 1 [MOD k] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨20+(L:ℤ)*w,?_⟩
    push_cast
    nlinarith
  have divZ : (L:ℤ) ∣ (k:ℤ)*p+1 := by
    refine ⟨-5*(k:ℤ)-1-k*k*w,?_⟩
    nlinarith [congrArg (fun u : ℤ => u*k) hw,congrArg (fun u : ℤ => u*k) eL,eL]
  have divides : L ∣ k*p+1 := by exact_mod_cast divZ
  obtain ⟨x,hx⟩ := divides
  have pp := hp.pos
  have xp : 1<x := by
    by_contra! h
    have := Nat.mul_le_mul_left L h
    have := Nat.mul_le_mul_right p kpos
    nlinarith
  have ord : x<k*p := by
    have := Nat.mul_le_mul_right x (by omega : 2≤L)
    omega
  refine ⟨p,hp,by omega,one,x,k*p,k*p*x,by omega,ord,?_,?_⟩
  · simpa using Nat.mul_lt_mul_of_pos_left xp (Nat.mul_pos kpos pp)
  · have xpositive : 0<x := by omega
    have e : (4:ℚ)*k*x=(k:ℚ)*p+1+x := by
      have prod : (4*k*x : ℕ)=k*p+1+x := by nlinarith [congrArg (fun t : ℕ => t*x) hL]
      exact_mod_cast prod
    push_cast
    field_simp
    nlinarith

def level (B K : ℕ) := 4*(B+K+2).factorial*(B+K+2).factorial

theorem large_factor_for_progression (B K p : ℕ) (hp : p.Prime)
    (cong : p ≡ 1 [MOD level B K]) :
    ∀ s x y z, 0<s → s≤B → 4*x=p+s → Sol p x y z →
      ∃ q, q.Prime ∧ K<q ∧ q ∣ x ∧ jacobiSym q s = -1 := by
  let F := (B+K+2).factorial
  let M := 4*F*F
  have fpos : 0<F := Nat.factorial_pos _
  have mpos : 0<M := by dsimp [M]; positivity
  have ppos := hp.pos
  have divM : M ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1≤p)).1 cong.symm
  obtain ⟨t,ht⟩ := divM
  have ep : p=1+M*t := by omega
  intro s x y z spos sb shift solx
  have sr : s%4=3 := by
    have pm : p%4=1 := by rw [ep]; dsimp [M]; rw [show 4*F*F*t=4*(F*F*t) by ring]; omega
    omega
  let a := (s+1)/4
  have seed : s+1=4*a := by dsimp [a]; omega
  obtain ⟨f,hf⟩ := Nat.dvd_factorial (Nat.succ_pos s) (show s+1≤B+K+2 by omega)
  change F=(s+1)*f at hf
  let c := 4*f*F
  let r := 1+c*t
  have mc : M=(s+1)*c := by
    dsimp [M,c]
    nth_rw 1 [hf]
    ring
  have rx : x=a*r := by
    dsimp [r]
    nlinarith [congrArg (fun w : ℕ => w*t) mc,congrArg (fun w : ℕ => w*(c*t)) seed]
  have fixed (v : ℕ) (dvd : v ∣ F) : r ≡ 1 [MOD v] := by
    obtain ⟨g,hg⟩ := dvd
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-(4*(f:ℤ)*g*t),?_⟩
    dsimp [r,c]
    have hh : (F:ℤ)=v*g := by exact_mod_cast hg
    rw [hh]
    ring
  have rs := fixed s (Nat.dvd_factorial spos (by omega))
  by_contra! bad
  have block := cofactor_obstruction p a r s hp (by dsimp [r]; omega) (by
    intro q hq d
    have qr := (Nat.modEq_zero_iff_dvd.mpr d)
    have large : K<q := by
      by_contra! small
      have forced := fixed q (Nat.dvd_factorial hq.pos (by omega))
      have impossible := Nat.modEq_zero_iff_dvd.mp (forced.symm.trans qr)
      exact hq.ne_one (Nat.dvd_one.mp impossible)
    have xc : q ∣ x := rx ▸ d.trans (dvd_mul_left _ _)
    have cop : r.Coprime s := by simpa [Nat.Coprime] using rs.gcd_eq
    have cp : (q:ℤ).gcd s=1 := by simpa [Nat.Coprime] using cop.coprime_dvd_left d
    exact (jacobiSym.eq_one_or_neg_one cp).resolve_right (bad q hq large xc))
    seed (by rw [←rx]; exact shift) rs
  exact block ⟨y,z,rx ▸ solx⟩

/-- Unconditional barrier to jointly bounding the offset and its
negative-character prime support on all solvable prime inputs. -/
theorem unbounded_factor_in_bounded_window (B K T : ℕ) :
    ∃ p, p.Prime ∧ T<p ∧ (∃ x y z, Sol p x y z) ∧
      ∀ s x y z, 0<s → s≤B → 4*x=p+s → Sol p x y z →
        ∃ q, q.Prime ∧ K<q ∧ q ∣ x ∧ jacobiSym q s = -1 := by
  obtain ⟨p,hp,big,h,sol⟩ := solvable_prime_in_progression (level B K) T
    (by unfold level; positivity)
  exact ⟨p,hp,big,sol,large_factor_for_progression B K p hp h⟩

#print axioms prime_pair_obstruction
#print axioms dickson_prime_window
#print axioms unbounded_factor_in_bounded_window
end ErdosStrausOrdered.PrimeWindows
