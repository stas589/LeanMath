import Mathlib

/-! A220847. We use the registered divisor sum and its reduced numerator.
The final two divisors recover all valuations belonging to the input's
prime support except possibly the valuation at the least prime.
Source: https://oeis.org/A220847. -/
namespace EngelSupport

def engelValue (n : ℕ) : ℚ :=
  ∑ d ∈ Nat.divisors n, 1 / ∏ e ∈ (Nat.divisors n).filter (· ≤ d), (e : ℚ)

def a (n : ℕ) : ℤ := (engelValue n).num

/-- Suffix products after each digit of the divisor list. -/
def horner (s : Finset ℕ) : ℕ := ∑ d ∈ s, ∏ e ∈ s.filter (d < ·), e

def value (n : ℕ) : ℕ := horner n.divisors

private theorem append_max (s : Finset ℕ) {b : ℕ} (H : ∀ x ∈ s, x < b) :
    horner (insert b s) = b * horner s + 1 := by
  have fresh : b ∉ s := fun h => (H b h).false
  have last : (insert b s).filter (b < ·) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | hx)
    · exact lt_irrefl _
    · exact (H x hx).asymm
  unfold horner
  rw [Finset.sum_insert fresh, last, Finset.prod_empty, Nat.add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.filter_insert, if_pos (H d hd), Finset.prod_insert]
  exact fun h => fresh (Finset.mem_filter.mp h).1

private theorem peel {s : Finset ℕ} {b : ℕ} (hb : b ∈ s) (h : ∀ x ∈ s, x ≤ b) :
    horner s = b * horner (s.erase b) + 1 := by
  have less (x) (hx : x ∈ s.erase b) : x < b :=
    lt_of_le_of_ne (h x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
  simpa only [Finset.insert_erase hb] using append_max (s.erase b) less

private theorem peel_input {n : ℕ} (hn : 0 < n) :
    value n = n * horner (n.divisors.erase n) + 1 :=
  peel (Nat.mem_divisors_self _ hn.ne') fun _ hx =>
    Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hx)

/-- The factors in the rational denominator are all coprime to the Horner numerator. -/
theorem a_eq_value {n : ℕ} (hn : 0 < n) : a n = value n := by
  let s := n.divisors
  let D := ∏ d ∈ s, d
  have pos : 0 < D := Finset.prod_pos fun d hd => Nat.pos_of_mem_divisors hd
  have co : (value n).Coprime n := by
    rw [peel_input hn, Nat.coprime_comm]; simp
  have cop : (value n).Coprime D :=
    Nat.coprime_prod_right_iff.mpr fun _ hd => co.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
  have ratio : engelValue n = (value n : ℚ) / (D : ℚ) := by
    apply (eq_div_iff (by exact_mod_cast pos.ne')).mpr
    change (∑ d ∈ s, 1 / ∏ e ∈ s.filter (· ≤ d), (e : ℚ)) * (D : ℚ) = (horner s : ℚ)
    unfold horner
    rw [Finset.sum_mul, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have split := Finset.prod_filter_mul_prod_filter_not s (· ≤ d) id
    simp only [id_eq, not_le] at split
    have positive : 0 < ∏ e ∈ s.filter (· ≤ d), e :=
      Finset.prod_pos fun _ he => Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
    dsimp [D]
    rw [← split, Nat.cast_mul, ← Nat.cast_prod]
    field_simp
  unfold a
  rw [ratio]
  simpa using Rat.num_div_eq_of_coprime (a := (value n : ℤ)) (b := (D : ℤ))
    (by exact_mod_cast pos) (by simpa using cop)

/-- The penultimate divisor of n is n / minFac n. This includes primes. -/
private theorem two_steps {n : ℕ} (hn : 1 < n) :
    ∃ t : ℕ, value n = n * (n / n.minFac * t + 1) + 1 := by
  let h := n / n.minFac
  have prime := Nat.minFac_prime (by omega : n ≠ 1)
  have prod : n.minFac * h = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have small : h < n := Nat.div_lt_self (by omega) prime.one_lt
  have hmem : h ∈ n.divisors.erase n := by
    apply Finset.mem_erase.mpr
    exact ⟨small.ne, Nat.mem_divisors.mpr ⟨⟨n.minFac, prod.symm.trans (Nat.mul_comm _ _)⟩, by omega⟩⟩
  have largest (x) (hx : x ∈ n.divisors.erase n) : x ≤ h := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
    obtain ⟨div, nz⟩ := Nat.mem_divisors.mp mem
    obtain ⟨k, eq⟩ := div
    have k2 : 2 ≤ k := by
      rcases k with _ | _ | k <;> simp_all
    have fac := Nat.minFac_le_of_dvd (n := n) k2 (show k ∣ n from ⟨x, by simpa [Nat.mul_comm] using eq⟩)
    exact (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).mpr ((Nat.mul_le_mul_left x fac).trans_eq eq.symm)
  exact ⟨_, (peel_input (by omega)).trans (by rw [peel hmem largest])⟩

/-- Every prime power in n away from its least prime is read exactly from a(n)-1. -/
private theorem read_from_penultimate {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (dh : p ∣ n / n.minFac) : (value n - 1).factorization p = n.factorization p := by
  obtain ⟨t, ht⟩ := two_steps hn
  have no : ¬ p ∣ n / n.minFac * t + 1 := by
    intro yes
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left dh t)).mpr yes)
  rw [ht, Nat.add_sub_cancel, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no, Nat.add_zero]

theorem read_exponent {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (div : p ∣ n)
    (diff : p ≠ n.minFac) : (value n - 1).factorization p = n.factorization p := by
  have eq := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have nd : ¬ p ∣ n.minFac := fun d =>
    diff ((Nat.dvd_prime_two_le (Nat.minFac_prime (by omega)) hp.two_le).mp d)
  have dh := (hp.dvd_mul.mp (eq ▸ div)).resolve_left nd
  exact read_from_penultimate hn hp dh

private theorem horner_mono {s t : Finset ℕ} (sub : s ⊆ t) (pos : ∀ x ∈ t, 0 < x) :
    horner s ≤ horner t := by
  apply le_trans (Finset.sum_le_sum (g := fun d => ∏ e ∈ t.filter (d < ·), e) ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  · intro d hd
    apply Finset.prod_le_prod_of_subset_of_one_le
    · exact Finset.filter_subset_filter _ sub
    · intro x hx _
      exact pos x (Finset.mem_filter.mp hx).1

private theorem strict_of_proper_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (dv : m ∣ n)
    (lt : m < n) : value m < value n := by
  have sub : m.divisors ⊆ n.divisors.erase n := by
    intro d hd
    have dm := Nat.dvd_of_mem_divisors hd
    exact Finset.mem_erase.mpr ⟨((Nat.le_of_dvd hm dm).trans_lt lt).ne, Nat.mem_divisors.mpr ⟨dm.trans dv,hn.ne'⟩⟩
  have le := horner_mono sub fun x hx => Nat.pos_of_mem_divisors (Finset.mem_erase.mp hx).2
  rw [peel_input hn]
  exact lt_of_le_of_lt le (by nlinarith [Nat.mul_le_mul_right (horner (n.divisors.erase n)) hn])

/-- On each fixed prime support the sequence is injective, for arbitrary exponents. -/
theorem fixed_prime_support {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (sup : ∀ p : ℕ, p.Prime → (p ∣ m ↔ p ∣ n)) (eq : a m = a n) : m = n := by
  have e : value m = value n := by
    rw [a_eq_value (by omega : 0 < m), a_eq_value (by omega : 0 < n)] at eq
    exact_mod_cast eq
  have pm := Nat.minFac_prime (by omega : m ≠ 1)
  have pn := Nat.minFac_prime (by omega : n ≠ 1)
  have mf : m.minFac = n.minFac := le_antisymm
    (Nat.minFac_le_of_dvd pn.two_le ((sup _ pn).mpr (Nat.minFac_dvd n)))
    (Nat.minFac_le_of_dvd pm.two_le ((sup _ pm).mp (Nat.minFac_dvd m)))
  have off (p : ℕ) (ne : p ≠ m.minFac) : m.factorization p = n.factorization p := by
    by_cases hp : p.Prime
    · by_cases d : p ∣ m
      · rw [← read_exponent hm hp d ne, ← read_exponent hn hp ((sup p hp).mp d) (mf ▸ ne), e]
      · rw [Nat.factorization_eq_zero_of_not_dvd d,
          Nat.factorization_eq_zero_of_not_dvd (fun h => d ((sup p hp).mpr h))]
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  have comparable : m ∣ n ∨ n ∣ m := by
    rcases le_total (m.factorization m.minFac) (n.factorization m.minFac) with l | r
    · left; apply (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp
      intro p; by_cases h : p = m.minFac
      · simpa [h] using l
      · exact (off p h).le
    · right; apply (Nat.factorization_le_iff_dvd (by omega) (by omega)).mp
      intro p; by_cases h : p = m.minFac
      · simpa [h] using r
      · exact (off p h).symm.le
  rcases comparable with d | d
  · have le := Nat.le_of_dvd (by omega : 0 < n) d
    by_contra ne
    exact (strict_of_proper_dvd (by omega) (by omega) d (by omega)).ne e
  · have le := Nat.le_of_dvd (by omega : 0 < m) d
    by_contra ne
    exact (strict_of_proper_dvd (by omega) (by omega) d (by omega)).ne e.symm

private theorem dvd_pred {n : ℕ} (hn : 0 < n) : n ∣ value n - 1 := by
  rw [peel_input hn, Nat.add_sub_cancel]
  exact dvd_mul_right _ _

private theorem pred_pos {n : ℕ} (hn : 1 < n) : 0 < value n - 1 := by
  obtain ⟨t, h⟩ := two_steps hn
  rw [h, Nat.add_sub_cancel]
  exact Nat.mul_pos (by omega) (by omega)

private theorem valuation_lower {n : ℕ} (hn : 1 < n) (p : ℕ) :
    n.factorization p ≤ (value n - 1).factorization p :=
  (Nat.factorization_le_iff_dvd (by omega) (pred_pos hn).ne').mpr (dvd_pred (by omega)) p

/-- If the multiplicity at a prime of the input is too small, it is exactly one
and that prime is the input's least prime factor. -/
theorem only_exception {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (d : p ∣ n)
    (miss : n.factorization p < (value n - 1).factorization p) :
    p = n.minFac ∧ n.factorization p = 1 := by
  have eq : p = n.minFac := by
    by_contra ne
    have := read_exponent hn hp d ne
    omega
  have no : ¬ p ∣ n / n.minFac := by
    intro hh
    have := read_from_penultimate hn hp hh
    omega
  have pos := Nat.div_pos (Nat.minFac_le (by omega : 0 < n)) (Nat.minFac_pos n)
  have prod : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  refine ⟨eq, ?_⟩
  calc
    n.factorization p = (n.minFac * (n / n.minFac)).factorization p := congrArg (fun z : ℕ => z.factorization p) prod.symm
    _ = 1 := by
      rw [Nat.factorization_mul (Nat.minFac_pos _).ne' pos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd no, ← eq, hp.factorization_self, Nat.add_zero]

def SupportSubset (x y : ℕ) := ∀ p : ℕ, p.Prime → p ∣ x → p ∣ y

/-- In a collision, strictly enlarging the support forces the common least prime
to occur once on the larger support and at least twice on the smaller support. -/
theorem nested_collision {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (sub : SupportSubset m n)
    (ne : m ≠ n) (ev : value m = value n) :
    m.minFac = n.minFac ∧ 1 < m.factorization m.minFac ∧ n.factorization n.minFac = 1 := by
  have nd : ¬ m ∣ n := by
    intro dv
    have hlt : m < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) dv) ne
    exact (strict_of_proper_dvd (by omega) (by omega) dv hlt).ne ev
  have notle : ¬ ∀ p, m.factorization p ≤ n.factorization p := by
    intro all
    exact nd ((Nat.factorization_le_iff_dvd (by omega) (by omega)).mp all)
  obtain ⟨p,hp⟩ := Classical.not_forall.mp notle
  have gt : n.factorization p < m.factorization p := by omega
  have prime : p.Prime := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_prime m bad] at gt
    omega
  have dm : p ∣ m := by
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at gt
    omega
  have dn := sub p prime dm
  have upper := valuation_lower hm p
  rw [ev] at upper
  obtain ⟨ep, one⟩ := only_exception hn prime dn (gt.trans_le upper)
  have e_min : m.minFac = p := le_antisymm (Nat.minFac_le_of_dvd prime.two_le dm)
    (ep ▸ Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      (sub m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)))
  exact ⟨e_min.trans ep, e_min ▸ (one ▸ gt), ep ▸ one⟩

/-- No three distinct preimages of one numerator have successively nested
prime supports. There is no bound on their sizes or divisor counts. -/
theorem no_three_nested {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (xy : SupportSubset x y) (yz : SupportSubset y z) (nxy : x ≠ y) (nyz : y ≠ z) :
    ¬ (a x = a y ∧ a y = a z) := by
  rintro ⟨e, f⟩
  rw [a_eq_value (by omega : 0 < x), a_eq_value (by omega : 0 < y)] at e
  rw [a_eq_value (by omega : 0 < y), a_eq_value (by omega : 0 < z)] at f
  have first := nested_collision hx hy xy nxy (by exact_mod_cast e)
  have second := nested_collision hy hz yz nyz (by exact_mod_cast f)
  omega

/-- A common divisor of the two inputs times a common divisor of their
respective largest proper divisors must divide the distance between inputs. -/
theorem gap_divisibility {m n g h : ℕ} (hm : 1 < m) (hn : 1 < n) (gm : g ∣ m) (gn : g ∣ n)
    (hm' : h ∣ m / m.minFac) (hn' : h ∣ n / n.minFac) (eq : a m = a n) :
    (↑(g*h) : ℤ) ∣ (n : ℤ) - m := by
  obtain ⟨x, ex⟩ := two_steps hm
  obtain ⟨y, ey⟩ := two_steps hn
  rw [a_eq_value (by omega : 0 < m), a_eq_value (by omega : 0 < n), ex, ey] at eq
  have E : m*(m/m.minFac*x+1) = n*(n/n.minFac*y+1) := by exact_mod_cast (by omega : (↑(m*(m/m.minFac*x+1)) : ℤ) = ↑(n*(n/n.minFac*y+1)))
  obtain ⟨b,hb⟩ := hm'
  obtain ⟨d,hd⟩ := hn'
  rw [hb, hd] at E
  obtain ⟨a,ma⟩ := gm
  obtain ⟨c,nc⟩ := gn
  rw [ma, nc] at E ⊢
  refine ⟨(a*b*x : ℕ) - (c*d*y : ℕ), ?_⟩
  have castE := congrArg (fun z : ℕ => (z : ℤ)) E
  push_cast at castE ⊢
  linarith only [castE]

private theorem square_value {p : ℕ} (hp : p.Prime) :
    value (p^2) = p^2*(p+1)+1 := by
  have large := hp.one_lt
  have lp : p < p^2 := by nlinarith
  have ds : (p^2).divisors = insert (p^2) (insert p {1}) := by
    rw [Nat.divisors_prime_pow hp 2, show Finset.range (2+1) = {0,1,2} by decide]
    ext x; simp [eq_comm, or_left_comm, or_comm, or_assoc]
  unfold value
  rw [ds, append_max _ (by simpa using And.intro lp (large.trans lp)),
    append_max _ (by simpa using large)]
  simp [horner, Finset.filter_singleton]

/-- Every distinct rival to a prime square divides p+1, with no restriction
on the rival's size or prime factorization. -/
theorem square_rival_divides {p n : ℕ} (hp : p.Prime) (hn : 1 < n) (ne : n ≠ p^2)
    (eq : a n = a (p^2)) : n ∣ p+1 := by
  have pos := hp.pos
  have one := hp.one_lt
  have e : value n = value (p^2) := by
    rw [a_eq_value (by omega : 0 < n), a_eq_value (by positivity : 0 < p^2)] at eq
    exact_mod_cast eq
  have dv := dvd_pred (show 0 < n by omega)
  rw [e, square_value hp, Nat.add_sub_cancel] at dv
  by_cases pd : p ∣ n
  · exfalso
    have ps : SupportSubset (p^2) n := by
      intro q hq h
      have qp := hq.dvd_of_dvd_pow h
      have same := (Nat.dvd_prime_two_le hp hq.two_le).mp qp
      simpa [same] using pd
    have nest := nested_collision (show 1 < p^2 by nlinarith) hn ps ne.symm e.symm
    have mf : p = n.minFac := (hp.pow_minFac (by decide : 2 ≠ 0)).symm.trans nest.1
    have notp : n ≠ p := by
      intro h; subst n
      have lt : p < p^2 := by nlinarith
      exact (strict_of_proper_dvd hp.pos (by positivity) (dvd_pow_self p (by decide : 2 ≠ 0)) lt).ne e
    have composite : ¬ n.Prime := fun h =>
      notp ((Nat.dvd_prime_two_le h hp.two_le).mp pd).symm
    have bound := Nat.minFac_sq_le_self (by omega : 0 < n) composite
    rw [← mf] at bound
    have bigger : p^2 < n := lt_of_le_of_ne bound ne.symm
    have pln : p < n := by nlinarith
    have hsub : ({1,p} : Finset ℕ) ⊆ n.divisors.erase n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hn.ne, Nat.one_mem_divisors.mpr (by omega)⟩
      · exact Finset.mem_erase.mpr ⟨pln.ne, Nat.mem_divisors.mpr ⟨pd,by omega⟩⟩
    have lower := horner_mono hsub fun _ hx => Nat.pos_of_mem_divisors (Finset.mem_erase.mp hx).2
    have base : horner ({1,p}:Finset ℕ) = p+1 := by
      rw [Finset.pair_comm, append_max _ (by simpa using one)]
      simp [horner, Finset.filter_singleton]
    rw [base] at lower
    rw [peel_input (by omega : 0 < n), square_value hp] at e
    have cmp := Nat.mul_lt_mul_of_lt_of_le bigger lower (by omega)
    omega
  · exact ((hp.coprime_iff_not_dvd.mpr pd).pow_left 2).symm.dvd_of_dvd_mul_left dv

/-- On writing p+1=n*k for a competing input, k must be 1 modulo
the largest proper divisor of n. -/
theorem square_rival_lift {p n : ℕ} (hp : p.Prime) (hn : 1 < n) (ne : n ≠ p^2)
    (eq : a n = a (p^2)) :
    ∃ k : ℕ, p+1 = n*k ∧ k % (n/n.minFac) = 1 % (n/n.minFac) := by
  obtain ⟨k, hk⟩ := square_rival_divides hp hn ne eq
  refine ⟨k,hk,?_⟩
  have pos := hp.pos
  rw [a_eq_value (by omega : 0 < n), a_eq_value (by positivity : 0 < p^2), square_value hp] at eq
  obtain ⟨t, h⟩ := two_steps hn
  rw [h] at eq
  have E : n*(n/n.minFac*t+1) = p^2*(p+1) := by
    exact Nat.add_right_cancel (Int.ofNat_inj.mp eq)
  have E' : n/n.minFac*t+1 = p^2*k := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    simpa [hk, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using E
  let d := n/n.minFac
  have dn : d ∣ n := Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
  have dp : d ∣ p+1 := hk ▸ dvd_mul_of_dvd_left dn k
  have d2 : d ∣ (p+1)*(p-1) := dvd_mul_of_dvd_left dp _
  have identity : p^2 = (p+1)*(p-1)+1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have mod2 : p^2 % d = 1 % d := by
    rw [identity,Nat.add_mod,Nat.mod_eq_zero_of_dvd d2, Nat.zero_add, Nat.mod_mod]
  have tmp := congrArg (· % d) E'
  change (d*t+1)%d = (p^2*k)%d at tmp
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right d t), Nat.zero_add, Nat.mod_mod,
      Nat.mul_mod, mod2, ← Nat.mul_mod, Nat.one_mul] at tmp
  exact tmp.symm

#print axioms fixed_prime_support
#print axioms no_three_nested
#print axioms gap_divisibility
#print axioms square_rival_lift

/-- Peeling a power of two removes just its largest divisor. -/
private theorem two_pow_step (j : ℕ) :
    value (2^(j+1)) = 2^(j+1)*value (2^j)+1 := by
  have ds : (2^(j+1)).divisors = insert (2^(j+1)) (2^j).divisors := by
    ext d
    simp only [Nat.mem_divisors_prime_pow Nat.prime_two, Finset.mem_insert]
    constructor
    · rintro ⟨i,hi,rfl⟩
      rcases Nat.eq_or_lt_of_le hi with h | h
      · exact Or.inl (h ▸ rfl)
      · exact Or.inr ⟨i,by omega,rfl⟩
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact ⟨_,le_rfl,rfl⟩
      · exact ⟨_,by omega,rfl⟩
  unfold value
  rw [ds]
  apply append_max
  intro d hd
  have le := Nat.le_of_dvd (by positivity : 0 < 2^j) (Nat.dvd_of_mem_divisors hd)
  have pos : 0 < 2^j := by positivity
  rw [pow_succ]
  omega

private theorem two_pow_large (a : ℕ) (ha : 5 ≤ a) : (2^a)^3 ≤ value (2^a) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [two_pow_step, pow_succ 2 a]
    have big : 8 ≤ 2^a := calc
      8 = 2^3 := by decide
      _ ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    have factor : 8 ≤ 2^a*2 := by omega
    have le := Nat.mul_le_mul factor ih
    nlinarith only [le]

/-- Every square of a Mersenne prime is isolated in the entire sequence. -/
theorem mersenne_square_isolated {p n s : ℕ} (hp : p.Prime) (hs : p+1 = 2^s)
    (hn : 0 < n) (eq : a n = a (p^2)) : n = p^2 := by
  by_contra ne
  have pos := hp.pos
  have large := hp.one_lt
  have e : value n = p^2*(p+1)+1 := by
    rw [a_eq_value hn, a_eq_value (by positivity : 0 < p^2), square_value hp] at eq
    exact_mod_cast eq
  have two : 1 < n := by
    by_contra! h
    have one : n=1 := by omega
    rw [one, show value 1 = 1 by decide] at e
    nlinarith
  obtain ⟨k,hk,lk⟩ := square_rival_lift hp two ne eq
  obtain ⟨a,_,en⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show n ∣ 2^s from ⟨k,hs.symm.trans hk⟩)
  obtain ⟨b,_,ek⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show k ∣ 2^s from ⟨n,(hs.symm.trans hk).trans (Nat.mul_comm _ _)⟩)
  subst n
  have a2 : 2 ≤ a := by
    by_contra! h
    have low : a=0 ∨ a=1 := by omega
    rcases low with rfl | rfl
    · exact (by decide : ¬ 1 < 2^0) two
    · rw [show value (2^1) = 3 by decide] at e
      nlinarith
  have b0 : b = 0 := by
    by_contra nz
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le a2
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have mf : (2^a).minFac = 2 := Nat.prime_two.pow_minFac (by omega)
    have dh : 2 ∣ 2^a/(2^a).minFac := by
      rw [mf,hi,pow_add]
      exact ⟨2^i,by omega⟩
    have dk : 2 ∣ k := by rw [ek,hj,pow_succ]; exact dvd_mul_left _ _
    have congr := congrArg (· % 2) lk
    rw [Nat.mod_mod_of_dvd _ dh, Nat.mod_mod_of_dvd _ dh,
        Nat.mod_eq_zero_of_dvd dk] at congr
    contradiction
  have equal : p+1 = 2^a := by simpa [ek,b0] using hk
  by_cases small : a < 5
  · have ep : p = 2^a-1 := by omega
    rw [ep] at e
    interval_cases a <;> revert e <;> decide
  · have bound := two_pow_large a (by omega)
    rw [e,← equal] at bound
    nlinarith

#print axioms mersenne_square_isolated
end EngelSupport
