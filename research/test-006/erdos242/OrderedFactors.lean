import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact fixed-first-denominator test for the *ordered* Erdős–Straus
problem. Both divisibility conditions are kept so that no coprimality
assumption or primality hypothesis is necessary. -/
namespace ErdosStrausOrdered

def Sol (n x y z : ℕ) : Prop :=
  0<x ∧ x<y ∧ y<z ∧ (4/n : ℚ)=1/x+1/y+1/z

theorem fixed_first (n x s : ℕ) (hn : 0<n) (hx : 0<x)
    (hs : 0<s) (shift : 4*x=n+s) :
    (∃ y z, Sol n x y z) ↔ ∃ d e : ℕ,
      d*e=(n*x)^2 ∧ d<e ∧ s*x<n*x+d ∧ s ∣ n*x+d ∧ s ∣ n*x+e := by
  let b := n*x
  have hb : 0<b := Nat.mul_pos hn hx
  have shiftQ : (4:ℚ)*x=n+s := by exact_mod_cast shift
  have identity (y z : ℕ) (hy : 0<y) (hz : 0<z) :
      ((4/n : ℚ)=1/x+1/y+1/z) ↔ s*y*z=b*(y+z) := by
    dsimp [b]
    field_simp
    constructor
    · intro h
      have eqn : (s:ℚ)*y*z=n*x*(y+z) := by
        nlinarith [congrArg (fun w : ℚ => w*y*z) shiftQ]
      exact_mod_cast eqn
    · intro h
      have eqn : (s:ℚ)*y*z=n*x*(y+z) := by exact_mod_cast h
      nlinarith [congrArg (fun w : ℚ => w*y*z) shiftQ]
  constructor
  · rintro ⟨y,z,_,xy,yz,frac⟩
    have eqn := (identity y z (by omega) (by omega)).1 frac
    have by' : b ≤ s*y := by
      by_contra! h
      nlinarith [Nat.mul_le_mul_right z h.le,Nat.mul_pos hb (by omega : 0<y)]
    have syz := Nat.mul_lt_mul_of_pos_left yz hs
    let d := s*y-b
    let e := s*z-b
    have hd : d+b=s*y := Nat.sub_add_cancel by'
    have he : e+b=s*z := Nat.sub_add_cancel (by omega)
    refine ⟨d,e,?_,by omega,?_,⟨y,by change b+d=s*y; omega⟩,⟨z,by change b+e=s*z; omega⟩⟩
    · change d*e=b^2
      nlinarith [congrArg (fun w : ℕ => w*(e+b)) hd,
        congrArg (fun w : ℕ => w*(s*y)) he,
        congrArg (fun w : ℕ => w*b) hd,congrArg (fun w : ℕ => w*b) he,
        congrArg (fun w : ℕ => w*s) eqn]
    · change s*x<b+d
      have := Nat.mul_lt_mul_of_pos_left xy hs
      omega
  · rintro ⟨d,e,prod,de,lower,⟨y,hy⟩,⟨z,hz⟩⟩
    change b+d=s*y at hy
    change b+e=s*z at hz
    change s*x<b+d at lower
    change d*e=b^2 at prod
    have xy : x<y := by
      by_contra! hh
      have := Nat.mul_le_mul_left s hh
      omega
    have yz : y<z := by
      by_contra! hh
      have := Nat.mul_le_mul_left s hh
      omega
    refine ⟨y,z,hx,xy,yz,(identity y z (by omega) (by omega)).2 ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hs
    nlinarith [congrArg (fun w : ℕ => w*(b+e)) hy,
      congrArg (fun w : ℕ => w*(s*y)) hz,
      congrArg (fun w : ℕ => w*b) hy,congrArg (fun w : ℕ => w*b) hz]

/-- Construct the two multiples of n using a divisor pair i,j of x=mij. -/
theorem pair_construction (n s m i j t : ℕ) (hm : 0<m) (hi : 0 < i) (ij : i < j)
    (ht : 0<t) (sn : s<n) (shift : 4*(m*i*j)=n+s) (pair : i+j=s*t) :
    Sol n (m*i*j) (n*(m*i*t)) (n*(m*j*t)) := by
  have hn : 0<n := by omega
  have hj : 0<j := by omega
  have left : m*i*j < n*(m*i*t) := by
    have := Nat.mul_lt_mul_of_pos_right sn (Nat.mul_pos (Nat.mul_pos hm hi) ht)
    nlinarith [congrArg (fun w : ℕ => w*(m*i)) pair]
  have right : n*(m*i*t) < n*(m*j*t) := by
    have := Nat.mul_lt_mul_of_pos_left ij (Nat.mul_pos (Nat.mul_pos hn hm) ht)
    nlinarith
  refine ⟨by positivity,left,right,?_⟩
  have sh : (4:ℚ)*(m*i*j)=n+s := by exact_mod_cast shift
  have pe : (i:ℚ)+j=s*t := by exact_mod_cast pair
  push_cast
  field_simp
  ring_nf at *
  nlinarith [congrArg (fun w : ℚ => w*t) sh,
    congrArg (fun w : ℚ => w*(m*i*j*t)) pe]

private def square7 (n : ℕ) : Prop := n%7=1 ∨ n%7=2 ∨ n%7=4

private theorem square7_mul {a b : ℕ} (ha : square7 a) (hb : square7 b) :
    square7 (a*b) := by
  unfold square7 at *
  rw [Nat.mul_mod]
  rcases ha with h|h|h <;> rcases hb with g|g|g <;> simp [h,g]

private theorem square7_of_factors (n : ℕ) (hn : 0<n)
    (factors : ∀ q, q.Prime → q ∣ n → square7 q) : square7 n := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact Or.inl rfl
  | prime_mul p a hp ih =>
    apply square7_mul (factors p hp (dvd_mul_right _ _))
    apply ih (by by_contra! h; simp [show a=0 by omega] at hn)
    exact fun q hq hqa => factors q hq (hqa.trans (dvd_mul_left _ _))

/-- For primes in the remaining 1 mod 24 class, offset seven is possible
(with unrestricted ordered y,z) exactly when x has a prime factor 3,5,6 mod 7. -/
theorem offset_seven_iff (p x : ℕ) (hp : p.Prime) (large : 7<p)
    (evenx : 2 ∣ x) (shift : 4*x=p+7) :
    (∃ y z, Sol p x y z) ↔
      ∃ q, q.Prime ∧ q ∣ x ∧ (q%7=3 ∨ q%7=5 ∨ q%7=6) := by
  have hx : 0<x := by omega
  constructor
  · intro sol
    obtain ⟨d,e,prod,_,_,hd,_⟩ := (fixed_first p x 7 hp.pos hx (by decide) shift).1 sol
    by_contra! no
    have xgood : ∀ q, q.Prime → q ∣ x → square7 q := by
      intro q hq div
      have ex := no q hq div
      have nz : q%7 ≠ 0 := by
        intro hz
        have h7q : 7 ∣ q := Nat.dvd_of_mod_eq_zero hz
        have h7x := h7q.trans div
        have h7p : 7 ∣ p := by omega
        rcases (Nat.dvd_prime hp).1 h7p with h|h <;> omega
      unfold square7
      omega
    have gx := square7_of_factors x hx xgood
    have gp : square7 p := by
      have g := square7_mul (show square7 4 from Or.inr (Or.inr rfl)) gx
      unfold square7 at *
      omega
    have gb := square7_mul gp gx
    have dg : square7 d := by
      have pp := hp.pos
      have pos : 0 < (p*x)^2 := by positivity
      apply square7_of_factors d (by by_contra! bad; rw [show d=0 by omega, zero_mul] at prod; omega)
      intro q hq hqd
      have hqb : q ∣ p*x := hq.dvd_of_dvd_pow (n:=2) (hqd.trans ⟨e,prod.symm⟩)
      rcases hq.dvd_mul.mp hqb with h|h
      · rcases (Nat.dvd_prime hp).1 h with h|h
        · exact False.elim (hq.ne_one h)
        · exact h ▸ gp
      · exact xgood q hq h
    unfold square7 at gb dg
    omega
  · rintro ⟨q,hq,hqx,hres⟩
    have build (i j m : ℕ) (hi : 0 < i) (ij : i < j)
        (eqx : x=m*i*j) (modulo : (i+j)%7=0) : ∃ y z, Sol p x y z := by
      let t := (i+j)/7
      have sum : i+j=7*t := by dsimp [t]; omega
      have hm : 0<m := by by_contra! bad; simp [show m=0 by omega] at eqx; omega
      rw [eqx] at shift ⊢
      exact ⟨_,_,pair_construction p 7 m i j t hm hi ij (by omega) large shift sum⟩
    have qtwo : q ≠ 2 := by rintro rfl; norm_num at hres
    have both : 2*q ∣ x :=
      ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm qtwo)).mul_dvd_of_dvd_of_dvd evenx hqx
    obtain ⟨m,hm⟩ := both
    rcases hres with h|h|h
    · exact build 1 (2*q) m (by decide) (by omega) (by rw [hm]; ring) (by omega)
    · exact build 2 q m (by decide) (by omega) (by rw [hm]; ring) (by omega)
    · obtain ⟨k,hk⟩ := hqx
      exact build 1 q k (by decide) hq.one_lt (by rw [hk]; ring) (by omega)

/-- Residue pairs of complementary factors. Removing duplicates bounds
the state space by s², independently of the size of the product. -/
def residues (s : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(1%s,1%s)]
  | q :: qs =>
    let recs := residues s qs
    ((recs.map (fun v => ((q*v.1)%s,v.2))) ++
      (recs.map (fun v => (v.1,(q*v.2)%s)))).eraseDups

theorem residues_spec (s : ℕ) (qs : List ℕ) (pr : ∀ q ∈ qs, Nat.Prime q) (i j : ℕ) :
    (i,j) ∈ residues s qs ↔ ∃ d e : ℕ, d*e=qs.prod ∧ d%s=i ∧ e%s=j := by
  induction qs generalizing i j with
  | nil =>
    simp only [residues,List.mem_singleton,List.prod_nil]
    constructor
    · rintro ⟨⟩
      exact ⟨1,1,rfl,rfl,rfl⟩
    · rintro ⟨d,e,h,hd,he⟩
      obtain ⟨rfl,rfl⟩ : d=1 ∧ e=1 := mul_eq_one.mp h
      rw [← hd,← he]
  | cons q qs ih =>
    have prime := pr q (by simp)
    have tail : ∀ r ∈ qs, Nat.Prime r := fun r hr => pr r (by simp [hr])
    simp only [residues,List.mem_eraseDups,List.mem_append,List.mem_map,List.prod_cons]
    constructor
    · rintro (⟨⟨a,b⟩,hab,eq⟩|⟨⟨a,b⟩,hab,eq⟩)
      · obtain ⟨d,e,h,hd,he⟩ := (ih tail a b).1 hab
        cases eq
        exact ⟨q*d,e,by rw [mul_assoc,h],by simp [←hd,Nat.mul_mod],he⟩
      · obtain ⟨d,e,h,hd,he⟩ := (ih tail a b).1 hab
        cases eq
        exact ⟨d,q*e,by rw [mul_left_comm,h],hd,by simp [←he,Nat.mul_mod]⟩
    · rintro ⟨d,e,h,rfl,rfl⟩
      rcases prime.dvd_mul.mp (show q ∣ d*e by rw [h]; exact dvd_mul_right _ _) with hd|he
      · obtain ⟨a,rfl⟩ := hd
        have ha : a*e=qs.prod := Nat.eq_of_mul_eq_mul_left prime.pos (by simpa [mul_assoc] using h)
        exact Or.inl ⟨(a%s,e%s),(ih tail _ _).2 ⟨a,e,ha,rfl,rfl⟩,by simp [Nat.mul_mod]⟩
      · obtain ⟨a,rfl⟩ := he
        have ha : d*a=qs.prod := Nat.eq_of_mul_eq_mul_left prime.pos (by simpa [mul_left_comm] using h)
        exact Or.inr ⟨(d%s,a%s),(ih tail _ _).2 ⟨d,a,ha,rfl,rfl⟩,by simp [Nat.mul_mod]⟩

/-- Exact test when the first denominator automatically comes first and
an equal pair of remaining denominators is arithmetically impossible. -/
theorem residue_test (n x s r : ℕ) (fs : List ℕ) (hn : 0<n) (hx : 0<x)
    (hs : 0<s) (shift : 4*x=n+s) (sn : s<n)
    (complement : ∀ k : ℕ, s ∣ n*x+k ↔ k%s=r)
    (diag : (n*x)%s ≠ r) (prime : ∀ q ∈ fs, Nat.Prime q)
    (product : fs.prod=(n*x)^2) :
    (∃ y z, Sol n x y z) ↔ (r,r) ∈ residues s fs := by
  rw [fixed_first n x s hn hx hs shift,residues_spec s fs prime,product]
  constructor
  · rintro ⟨d,e,h,_,_,hd,he⟩
    exact ⟨d,e,h,(complement d).1 hd,(complement e).1 he⟩
  · rintro ⟨d,e,h,hd,he⟩
    have ne : d≠e := by
      rintro rfl
      have de : d=n*x := by
        apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
        simpa [pow_two] using h
      exact diag (de ▸ hd)
    have low := Nat.mul_lt_mul_of_pos_right sn hx
    rcases lt_or_gt_of_ne ne with de|ed
    · exact ⟨d,e,h,de,by omega,(complement d).2 hd,(complement e).2 he⟩
    · exact ⟨e,d,by simpa [mul_comm] using h,ed,by omega,(complement e).2 he,(complement d).2 hd⟩

private theorem char_one_from_primes (s a : ℕ) (ha : 0<a)
    (all : ∀ q, q.Prime → q ∣ a → jacobiSym q s = 1) : jacobiSym a s = 1 := by
  induction a using induction_on_primes with
  | zero => omega
  | one => exact jacobiSym.one_left s
  | prime_mul p a hp ih =>
    rw [Nat.cast_mul,jacobiSym.mul_left,all p hp (dvd_mul_right _ _),one_mul]
    apply ih (by by_contra! h; simp [show a=0 by omega] at ha)
    exact fun q hq hqa => all q hq (hqa.trans (dvd_mul_left _ _))

/-- Reciprocity forces each prime factor of (P²+s)/4 into the positive
Jacobi character, provided P is prime and exceeds s. -/
private theorem char_of_square_shift_factor (P s x q : ℕ) (hp : P.Prime)
    (hbig : s<P) (hs : s%4=3) (off : 4*x=P^2+s) (hq : q.Prime) (div : q ∣ x) :
    jacobiSym q s = 1 := by
  have os : Odd s := Nat.odd_iff.mpr (by omega)
  have pd : ¬P ∣ s := Nat.not_dvd_of_pos_of_lt (by omega) hbig
  have pq : P ≠ q := by
    rintro rfl
    have dsum : P ∣ P^2+s := off ▸ (div.trans (dvd_mul_left x 4))
    exact pd ((Nat.dvd_add_right (dvd_pow_self P (by decide : 2≠0))).mp dsum)
  have cop : (P:ℤ).gcd q=1 := by
    simpa [Nat.Coprime] using ((Nat.coprime_primes hp hq).2 pq)
  by_cases qtwo : q=2
  · subst q
    have op := hp.odd_of_ne_two (by omega)
    have psq : P^2%8=1 := by
      obtain ⟨k,hk⟩ := op
      obtain ⟨l,hl⟩ | ⟨l,hl⟩ := Nat.even_or_odd k
      · rw [hk,hl]; ring_nf; omega
      · rw [hk,hl]; ring_nf; omega
    obtain ⟨t,ht⟩ := div
    have s8 : s%8=7 := by omega
    rw [show (↑(2:ℕ) : ℤ)=2 by rfl,jacobiSym.at_two os,ZMod.χ₈_nat_mod_eight,s8]
    decide
  · have oq := hq.odd_of_ne_two qtwo
    have eqmod : (-(s:ℤ)) ≡ (P:ℤ)^2 [ZMOD q] := by
      apply Int.modEq_iff_dvd.mpr
      obtain ⟨k,hk⟩ := div
      refine ⟨4*k,?_⟩
      have off' : (4:ℤ)*x=P^2+s := by exact_mod_cast off
      have hk' : (x:ℤ)=q*k := by exact_mod_cast hk
      nlinarith
    have good : jacobiSym (-(s:ℤ)) q=1 :=
      (jacobiSym.mod_left' eqmod).trans (jacobiSym.sq_one' cop)
    rw [jacobiSym.neg _ oq] at good
    have rem := Nat.odd_iff.mp oq
    rcases (show q%4=1 ∨ q%4=3 by omega) with h1|h3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 os]
      simpa [ZMod.χ₄_nat_one_mod_four h1] using good
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hs]
      simpa [ZMod.χ₄_nat_three_mod_four h3] using good

theorem square_shift_obstruction (P s x : ℕ) (hp : P.Prime) (big : s<P)
    (hs : s%4=3) (off : 4*x=P^2+s) (one : P ≡ 1 [MOD s]) :
    ¬ ∃ y z, Sol (P^2) x y z := by
  intro sol
  have Ppos := hp.pos
  have npos : 0<P^2 := by positivity
  have xpos : 0<x := by omega
  have bpos := Nat.mul_pos npos xpos
  have hP : jacobiSym P s=1 := by
    have modP : (P:ℤ) ≡ 1 [ZMOD s] := by exact_mod_cast (Int.natCast_modEq_iff.mpr one)
    exact (jacobiSym.mod_left' modP).trans (jacobiSym.one_left s)
  have chars (q : ℕ) (hq : q.Prime) (dvd : q ∣ P^2*x) : jacobiSym q s=1 := by
    rcases hq.dvd_mul.mp dvd with h|h
    · have hpq := hq.dvd_of_dvd_pow h
      rcases (Nat.dvd_prime hp).1 hpq with h|h
      · exact False.elim (hq.ne_one h)
      · exact h ▸ hP
    · exact char_of_square_shift_factor P s x q hp big hs off hq h
  have good := char_one_from_primes s _ bpos chars
  obtain ⟨d,e,prod,_,_,dvd,_⟩ := (fixed_first _ _ s npos xpos (by omega) off).1 sol
  have dpos : 0<d := by
    by_contra! h
    rw [show d=0 by omega,zero_mul] at prod
    have := pow_pos bpos 2
    omega
  have gd : jacobiSym d s=1 := by
    apply char_one_from_primes s d dpos
    exact fun q hq hqd => chars q hq (hq.dvd_of_dvd_pow (n:=2) (hqd.trans ⟨e,prod.symm⟩))
  have dm : (d:ℤ) ≡ -((P^2*x:ℕ):ℤ) [ZMOD s] := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨k,hk⟩ := dvd
    refine ⟨-(k:ℤ),?_⟩
    have h : ((P^2*x:ℕ):ℤ) + d = (s:ℤ)*k := by exact_mod_cast hk
    linarith
  have mismatch := jacobiSym.mod_left' dm
  rw [gd,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_three_mod_four hs,good] at mismatch
  omega

private theorem window_for_prime (B P : ℕ) (hP : P.Prime) (big : B+2<P)
    (cong : P ≡ 1 [MOD B.factorial]) :
    ∀ x y z, Sol (P^2) x y z → P^2+B<4*x := by
  intro x y z sol
  by_contra! bound
  obtain ⟨hx,xy,yz,frac⟩ := sol
  have ppos := hP.pos
  have npos : 0<P^2 := by positivity
  have hy : 0<y := by omega
  have hz : 0<z := by omega
  have more : P^2<4*x := by
    by_contra! h
    have low := Nat.mul_le_mul_right (y*z) h
    have positive := Nat.mul_pos (Nat.mul_pos npos hx) hy
    field_simp at frac
    norm_cast at frac
    nlinarith
  let s := 4*x-P^2
  have hs : P^2+s=4*x := by dsimp [s]; omega
  have spos : 0<s := by omega
  have rem : s%4=3 := by
    obtain ⟨k,hk⟩ := hP.odd_of_ne_two (by omega)
    have hsq : P^2%4=1 := by rw [hk]; ring_nf; omega
    omega
  apply square_shift_obstruction P s x hP (by omega) rem hs.symm
    (cong.of_dvd (Nat.dvd_factorial spos (by omega)))
  exact ⟨y,z,hx,xy,yz,frac⟩

/-- For every window choose arbitrarily large prime squares which actually
have ordered solutions, all lying outside the window. -/
theorem unbounded_attained_square_window (B T : ℕ) :
    ∃ P : ℕ, P.Prime ∧ T<P ∧ (∃ x y z, Sol (P^2) x y z) ∧
      ∀ x y z, Sol (P^2) x y z → P^2+B<4*x := by
  let k := B.factorial
  let L := 4*k-1
  have kpos : 0<k := Nat.factorial_pos _
  have hL : L+1=4*k := by dsimp [L]; omega
  have eL : (L:ℤ)+1=4*k := by exact_mod_cast hL
  have Lpos : 1<L := by omega
  have inv : IsCoprime (1-20*(k:ℤ)) ((k*L:ℕ):ℤ) := by
    refine ⟨1-5*(k:ℤ),-25,?_⟩
    push_cast
    nlinarith [congrArg (fun w : ℤ => w*k) eL]
  obtain ⟨P,hi,hP,cong⟩ := Nat.forall_exists_prime_gt_and_zmodEq
    (T+B+8+L) (Nat.ne_of_gt (Nat.mul_pos kpos (by omega : 0<L))) inv
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp cong
  push_cast at hw
  have one : P ≡ 1 [MOD k] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨20+(L:ℤ)*w,?_⟩
    push_cast
    nlinarith
  have divides : L ∣ k*P+1 := by
    have divZ : (L:ℤ) ∣ (k:ℤ)*P+1 := by
      refine ⟨-5*(k:ℤ)-1-k*k*w,?_⟩
      nlinarith [congrArg (fun u : ℤ => u*k) hw,
        congrArg (fun u : ℤ => u*k) eL,eL]
    exact_mod_cast divZ
  obtain ⟨x,hx⟩ := divides
  have ppos := hP.pos
  have xbig : 1<x := by
    by_contra! h
    have ub := Nat.mul_le_mul_left L h
    have lb := Nat.mul_le_mul_right P kpos
    nlinarith
  have ord : x<k*P := by
    have ub := Nat.mul_le_mul_right x (by omega : 2≤L)
    omega
  refine ⟨P,hP,by omega,?_,window_for_prime B P hP (by omega) one⟩
  refine ⟨P*x,P*(k*P),P*(k*P*x),by positivity,Nat.mul_lt_mul_of_pos_left ord ppos,?_,?_⟩
  · have := Nat.mul_lt_mul_of_pos_left xbig (Nat.mul_pos kpos ppos)
    exact Nat.mul_lt_mul_of_pos_left (by simpa using this) ppos
  · have xpositive : 0<x := by omega
    have eqn : (4:ℚ)*k*x=(k:ℚ)*P+1+x := by
      have prod : (4*k*x : ℕ)=k*P+1+x := by nlinarith [congrArg (fun t : ℕ => t*x) hL]
      exact_mod_cast prod
    push_cast
    field_simp
    nlinarith [eqn]

#print axioms fixed_first
#print axioms pair_construction
#print axioms offset_seven_iff
#print axioms residue_test
#print axioms square_shift_obstruction
#print axioms unbounded_attained_square_window
end ErdosStrausOrdered
