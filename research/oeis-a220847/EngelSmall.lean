import Mathlib

/-! A220847. The numerator for an increasing list of divisors starts at
zero and each divisor d updates it by h ↦ d*h+1 (the common denominator
is their product). The final numerator is 1 modulo the input n and so
is coprime to this denominator, all of whose prime factors divide n.
The theorem below proves injectivity when each input has at most four
divisors. Besides 1 and primes, these inputs are prime squares, prime
cubes, or products of distinct primes. For a four-divisor input n with
largest proper divisor h, its numerator is n*(n+h+1)+1. For a prime
square p² it is p²*(p+1)+1.

The earlier reduction (Left to Solve PR 132639) treats distinct-prime
semiprimes. Here the mixed square/cube/semiprime cases give the complete
four-divisor bound, starting directly from the registered rational sum.

Sources: https://oeis.org/A220847 and
https://lefttosolve.com/p/oeis-a220847. -/
namespace EngelSmall

def numerator (ds : List ℕ) : ℕ := ds.foldl (fun h d => d*h+1) 0

def squareNum (p : ℕ) := p^2*(p+1)+1
def fourNum (n h : ℕ) := n*(n+h+1)+1

theorem square_formula (p : ℕ) : numerator [1,p,p^2] = squareNum p := by
  simp [numerator, squareNum]
theorem four_formula (u h : ℕ) :
    numerator [1,u,h,u*h] = fourNum (u*h) h := by
  simp only [numerator, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]; unfold fourNum; ring

private theorem four_lt {n m h s : ℕ} (a : n < m) (b : h ≤ s) :
    fourNum n h < fourNum m s := by
  unfold fourNum
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_lt_of_le a (by omega) (by omega)) 1

private theorem coprime_four_lt_ne {n m h s : ℕ} (hn : 0 < n) (hh : h < n)
    (lt : n < m) (co : n.Coprime m) : fourNum n h ≠ fourNum m s := by
  intro eq
  have E : n*(n+h+1) = m*(m+s+1) := by simpa [fourNum] using eq
  have d : m ∣ n+h+1 := co.symm.dvd_of_dvd_mul_left (E ▸ dvd_mul_right m _)
  have lower : m < n+h+1 := by
    by_contra! hle
    have := Nat.mul_le_mul_left n hle
    nlinarith [Nat.mul_pos (Nat.sub_pos_of_lt lt) (show 0 < m by omega)]
  obtain ⟨k,hk⟩ := d
  rcases k with _ | _ | k
  · simp_all
  · simp_all
  · nlinarith

/-- A square and a four-divisor input coprime to its prime base. -/
theorem square_four_coprime {p n h : ℕ} (hn : 4 ≤ n)
    (hh : h < n) (co : p.Coprime n) : squareNum p ≠ fourNum n h := by
  intro eq
  have E : p^2*(p+1) = n*(n+h+1) := by simpa [squareNum,fourNum] using eq
  have d : n ∣ p+1 := (co.pow_left 2).symm.dvd_of_dvd_mul_left (E ▸ dvd_mul_right n _)
  have le := Nat.le_of_dvd (by omega : 0 < p+1) d
  have small : n+h+1 < p^2 := by nlinarith [sq_nonneg (p-3 : ℤ), Nat.le_mul_self p]
  have := Nat.mul_lt_mul_of_le_of_lt le small (by omega : 0 < p+1)
  nlinarith

private theorem prime_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q) : p = q := (Nat.dvd_prime_two_le hq hp.two_le).mp h

theorem square_semiprime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (qr : q < r) : squareNum p ≠ fourNum (q*r) r := by
  have q2 := hq.two_le
  have r2 := hr.two_le
  by_cases d : p ∣ q*r
  · intro eq
    have E : p^2*(p+1) = q*r*(q*r+r+1) := by simpa [squareNum, fourNum] using eq
    rcases hp.dvd_mul.mp d with dq | dr
    · obtain rfl := prime_eq_of_dvd hp hq dq
      nlinarith [Nat.mul_self_le_mul_self (show p+1 ≤ r by omega)]
    · obtain rfl := prime_eq_of_dvd hp hr dr
      have E' : p*(p+1) = q*(q*p+p+1) := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        nlinarith only [E]
      have dm : p ∣ q*(q*p+p+1) := E' ▸ dvd_mul_right p _
      rcases hp.dvd_mul.mp dm with bad | bad
      · exact (Nat.not_dvd_of_pos_of_lt hq.pos qr) bad
      · have : (q*p+p+1)%p = 0 := Nat.mod_eq_zero_of_dvd bad
        simp [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt] at this
  · apply square_four_coprime (by nlinarith) (by nlinarith) (hp.coprime_iff_not_dvd.mpr d)

theorem square_cube {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    squareNum p ≠ fourNum (q^3) (q^2) := by
  have h := hq.two_le
  by_cases eq : p = q
  · subst q
    intro eq
    have h2 := hp.two_le
    simp [squareNum, fourNum] at eq
    nlinarith [show p^2 < p^3 by nlinarith [Nat.mul_self_le_mul_self h2, Nat.pow_lt_pow_right hp.one_lt (by decide : 2 < 3)]]
  · have co := hp.coprime_iff_not_dvd.mpr (fun d => eq (prime_eq_of_dvd hp hq d))
    apply square_four_coprime _ _ (co.pow_right 3)
    · nlinarith [Nat.pow_le_pow_left h 3]
    · exact Nat.pow_lt_pow_right hq.one_lt (by decide)

private theorem coprime_four_inj {n m h s : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hh : h < n) (hs : s < m) (co : n.Coprime m)
    (eq : fourNum n h = fourNum m s) : n = m := by
  rcases lt_trichotomy n m with less | same | greater
  · exact False.elim (coprime_four_lt_ne hn hh less co eq)
  · exact same
  · exact False.elim (coprime_four_lt_ne hm hs greater co.symm eq.symm)

def pairNum (a b : ℕ) := fourNum (a*b) (max a b)

private theorem pair_swap (a b : ℕ) : pairNum a b = pairNum b a := by
  simp only [pairNum, Nat.mul_comm a b, max_comm a b]

private theorem pair_fixed {a b c : ℕ} (ha : 0 < a) (eq : pairNum a b = pairNum a c) :
    b = c := by
  have mono : StrictMono (pairNum a) := fun x y lt =>
    four_lt ((Nat.mul_lt_mul_left ha).mpr lt) (max_le_max_left a lt.le)
  exact mono.injective eq

private theorem max_lt_prod {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : max a b < a*b := by
  apply max_lt <;> nlinarith [Nat.mul_le_mul ha hb]

theorem cube_semiprime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (qr : q < r) : fourNum (p^3) (p^2) ≠ fourNum (q*r) r := by
  have h2 := hp.two_le
  have hpp : p < p^2 := by nlinarith
  have hcube : pairNum p (p^2) = fourNum (p^3) (p^2) := by
    unfold pairNum
    rw [max_eq_right hpp.le, pow_succ p 2, Nat.mul_comm p]
  have hsemi : pairNum q r = fourNum (q*r) r := by simp [pairNum, max_eq_right qr.le]
  intro eq
  have pairs := hcube.trans (eq.trans hsemi.symm)
  by_cases d : p ∣ q*r
  · rcases hp.dvd_mul.mp d with dq | dr
    · obtain rfl := prime_eq_of_dvd hp hq dq
      have es := pair_fixed hp.pos pairs
      have dvd : p ∣ r := es ▸ dvd_pow_self p (by decide : 2 ≠ 0)
      exact (Nat.ne_of_lt qr) (prime_eq_of_dvd hp hr dvd)
    · obtain rfl := prime_eq_of_dvd hp hr dr
      have es := pair_fixed hp.pos (pairs.trans (pair_swap q p))
      omega
  · have co := hp.coprime_iff_not_dvd.mpr d
    have same := coprime_four_inj (by positivity : 0 < p^3) (Nat.mul_pos hq.pos hr.pos)
      (Nat.pow_lt_pow_right hp.one_lt (by decide : 2 < 3))
      (lt_of_le_of_lt (le_max_right q r) (max_lt_prod hq.two_le hr.two_le)) (co.pow_left 3) eq
    exact d (same ▸ dvd_pow_self _ (by decide : 3 ≠ 0))

theorem semiprime_inj {a b c d : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : c.Prime) (hd : d.Prime) (eq : pairNum a b = pairNum c d) : a*b = c*d := by
  by_cases ac : a ∣ c*d
  · rcases ha.dvd_mul.mp ac with h | h
    · obtain rfl := prime_eq_of_dvd ha hc h
      rw [pair_fixed ha.pos eq]
    · obtain rfl := prime_eq_of_dvd ha hd h
      rw [pair_fixed ha.pos (eq.trans (pair_swap c a)), Nat.mul_comm]
  by_cases bc : b ∣ c*d
  · rcases hb.dvd_mul.mp bc with h | h
    · obtain rfl := prime_eq_of_dvd hb hc h
      rw [pair_fixed hb.pos ((pair_swap b a).trans eq), Nat.mul_comm]
    · obtain rfl := prime_eq_of_dvd hb hd h
      rw [pair_fixed hb.pos ((pair_swap b a).trans (eq.trans (pair_swap c b)))]
  exact coprime_four_inj (Nat.mul_pos ha.pos hb.pos) (Nat.mul_pos hc.pos hd.pos)
    (max_lt_prod ha.two_le hb.two_le) (max_lt_prod hc.two_le hd.two_le)
    ((ha.coprime_iff_not_dvd.mpr ac).mul_left (hb.coprime_iff_not_dvd.mpr bc)) eq

/-- The rational expression in the registered A220847 statement. -/
def engelValue (n : ℕ) : ℚ :=
  ∑ d ∈ Nat.divisors n, 1 / ∏ e ∈ (Nat.divisors n).filter (· ≤ d), (e : ℚ)

def a (n : ℕ) : ℤ := (engelValue n).num

private theorem reduced_num {u v : ℕ} (hv : 0 < v) (co : u.Coprime v) :
    ((u : ℚ) / v).num = (u : ℤ) := by
  simpa using (Rat.num_div_eq_of_coprime (a := (u : ℤ)) (b := (v : ℤ))
    (by exact_mod_cast hv) (by simpa using co))

private theorem step_coprime (n z : ℕ) : (n*z+1).Coprime n := by
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
  simp

private theorem four_divs_value {u v : ℕ} (hu : 1 < u) (hv : u < v)
    (ds : (u*v).divisors = {1,u,v,u*v}) : a (u*v) = fourNum (u*v) v := by
  have hn : v < u*v := by nlinarith
  have h₁ : 1 < v := by omega
  have h₂ : u < u*v := by omega
  have h₃ : 1 < u*v := by omega
  have val : engelValue (u*v) = (fourNum (u*v) v : ℚ) / ((u*v : ℕ)^2 : ℕ) := by
    unfold engelValue
    rw [ds]
    simp [Finset.filter_insert, Finset.filter_singleton, fourNum, hu.le, hv.le, hn.le,
      h₁.le, h₂.le, h₃.le, ne_of_lt, *, not_le_of_gt]
    field_simp [show (u:ℚ) ≠ 0 by positivity, show (v:ℚ) ≠ 0 by positivity]
    ring
  rw [a, val, reduced_num (by positivity)]
  exact (step_coprime (u*v) (u*v+v+1)).pow_right 2

private theorem square_value {p : ℕ} (hp : p.Prime) : a (p^2) = squareNum p := by
  have h := hp.one_lt
  have h' : p < p^2 := by nlinarith
  have h'' : 1 < p^2 := by omega
  have ds : (p^2).divisors = {1,p,p^2} := by
    rw [Nat.divisors_prime_pow hp]
    ext x
    rw [show Finset.range (2+1) = {0,1,2} by decide]
    simp [eq_comm, or_left_comm]
  have val : engelValue (p^2) = (squareNum p : ℚ) / (p^3 : ℕ) := by
    unfold engelValue
    rw [ds]
    simp [Finset.filter_insert, Finset.filter_singleton, h.le, h'.le, h''.le, *, ne_of_lt, not_le_of_gt, squareNum]
    field_simp [show (p:ℚ) ≠ 0 by positivity]
    ring
  rw [a, val, reduced_num (by positivity)]
  have cp := step_coprime p (p*(p+1))
  have ee : squareNum p = p*(p*(p+1))+1 := by unfold squareNum; ring
  rw [ee]
  exact cp.pow_right 3

private theorem cube_value {p : ℕ} (hp : p.Prime) : a (p^3) = fourNum (p^3) (p^2) := by
  have h := hp.one_lt
  have hh : p*(p^2) = p^3 := by ring
  rw [← hh]
  apply four_divs_value h (by nlinarith)
  rw [hh,Nat.divisors_prime_pow hp]
  ext x
  rw [show Finset.range (3+1) = {0,1,2,3} by decide]
  simp [eq_comm, or_left_comm]

private theorem semiprime_value {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pq : p < q) : a (p*q) = fourNum (p*q) q := by
  apply four_divs_value hp.one_lt pq
  have co := hp.coprime_iff_not_dvd.mpr (fun d => pq.ne (prime_eq_of_dvd hp hq d))
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    refine ⟨?_, Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · rw [co.card_divisors_mul, hp.divisors, hq.divisors]
    have hp1 := hp.one_lt
    have hq1 := hq.one_lt
    have hpn := lt_of_le_of_lt (le_max_left p q) (max_lt_prod hp.two_le hq.two_le)
    have hqn := lt_of_le_of_lt (le_max_right p q) (max_lt_prod hp.two_le hq.two_le)
    simp [ne_of_lt, *, (hp1.trans hpn).ne]

inductive Shape : ℕ → Prop
  | one : Shape 1
  | prime {p : ℕ} : p.Prime → Shape p
  | square {p : ℕ} : p.Prime → Shape (p^2)
  | cube {p : ℕ} : p.Prime → Shape (p^3)
  | semi {p q : ℕ} : p.Prime → q.Prime → p < q → Shape (p*q)

private theorem classify_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : 2 ≤ r)
    (bound : (p*q*r).divisors.card ≤ 4) : Shape (p*q*r) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpq : p < p*q := by nlinarith
  have hqq : q < p*q := by nlinarith
  have ht : p*q < p*q*r := by nlinarith [Nat.mul_le_mul_right (p*q) hr]
  have zero : p*q*r ≠ 0 := by positivity
  have sub : ({1,p,p*q,p*q*r} : Finset ℕ) ⊆ (p*q*r).divisors := by
    intro x h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [Nat.mem_divisors]
    refine ⟨?_,zero⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_right _ _
    · exact dvd_rfl
  have same := Finset.eq_of_subset_of_card_le sub (by
    calc
      _ ≤ 4 := bound
      _ = _ := by simp [hp.one_lt.ne, (hp.one_lt.trans hpq).ne,
        ((hp.one_lt.trans hpq).trans ht).ne, hpq.ne, (hpq.trans ht).ne, ht.ne])
  have choices (x : ℕ) (d : x ∣ p*q*r) : x = 1 ∨ x = p ∨ x = p*q ∨ x = p*q*r := by
    have mem := Nat.mem_divisors.mpr ⟨d,zero⟩
    rw [← same] at mem
    simpa only [Finset.mem_insert, Finset.mem_singleton] using mem
  have opts := choices q (dvd_mul_of_dvd_left (dvd_mul_left q p) r)
  have eqp : q = p := by omega
  have dpr : p*r ∣ p*q*r := ⟨q,by ring⟩
  have opts' := choices (p*r) dpr
  have lower : p < p*r := by nlinarith
  have upper : p*r < p*q*r := by nlinarith [Nat.mul_lt_mul_of_pos_right hpq (by omega : 0 < r)]
  have eqr := Nat.eq_of_mul_eq_mul_left hp.pos (show p*r = p*q by omega)
  subst r
  subst q
  convert Shape.cube hp using 1
  ring

private theorem shape_of_card {n : ℕ} (hn : 0 < n) (bound : n.divisors.card ≤ 4) :
    Shape n := by
  by_cases one : n = 1
  · subst n; exact Shape.one
  obtain ⟨p,hp,m,rfl⟩ := Nat.exists_prime_and_dvd one
  by_cases hm : m = 1
  · simpa [hm] using Shape.prime hp
  by_cases prime : m.Prime
  · rcases lt_trichotomy p m with lt | eq | gt
    · exact Shape.semi hp prime lt
    · subst m; simpa [pow_two] using Shape.square hp
    · simpa [Nat.mul_comm] using Shape.semi prime hp gt
  obtain ⟨q,hq,r,rfl⟩ := Nat.exists_prime_and_dvd hm
  have hr : r ≠ 1 := fun e => prime (by simpa [e] using hq)
  have pos : 0 < r := by by_contra! h; simp [show r = 0 by omega] at hn
  rw [← Nat.mul_assoc] at bound ⊢
  exact classify_three hp hq (by omega) bound

private theorem prime_value {p : ℕ} (hp : p.Prime) : a p = (p+1 : ℕ) := by
  have h := hp.one_lt
  have E : engelValue p = ((p+1 : ℕ) : ℚ)/p := by
    simp [engelValue, hp.divisors, Finset.filter_insert, Finset.filter_singleton, h.le, h.ne,
      not_le_of_gt h]
    field_simp [show (p:ℚ) ≠ 0 by positivity]
  rw [a, E, reduced_num hp.pos]
  simp

private theorem square_inj {p q : ℕ} (e : squareNum p = squareNum q) : p^2 = q^2 := by
  have mono : StrictMono squareNum := by
    intro x y lt
    unfold squareNum
    gcongr
  rw [mono.injective e]

private theorem cube_inj {p q : ℕ} (e : fourNum (p^3) (p^2) = fourNum (q^3) (q^2)) :
    p^3 = q^3 := by
  have mono : StrictMono (fun x : ℕ => fourNum (x^3) (x^2)) := by
    intro x y lt
    apply four_lt <;> gcongr
  rw [mono.injective e]

private theorem prime_composite_ne {p n z : ℕ} (hp : p.Prime) (hn : 1 < n) (hz : 1 < z) :
    p+1 ≠ n*z+1 := by
  intro eq
  have prod : n*z = p := by omega
  have dvd : n ∣ p := prod ▸ dvd_mul_right n z
  have same := (Nat.dvd_prime_two_le hp hn).mp dvd
  nlinarith


private theorem one_value : a 1 = 1 := by norm_num [a, engelValue, Finset.filter_singleton]

/-- Krizek's injectivity conjecture on all inputs with at most four divisors. -/
theorem injective_at_most_four {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cm : m.divisors.card ≤ 4) (cn : n.divisors.card ≤ 4) (e : a m = a n) : m = n := by
  have sm := shape_of_card hm cm
  have sn := shape_of_card hn cn
  clear hm hn cm cn
  cases sm with
  | one =>
    cases sn with
    | one =>
      rfl
    | @prime r hr =>
      have E : 1 = n+1 := by
        rw [one_value, prime_value hr] at e
        exact_mod_cast e
      have h := hr.two_le
      exfalso
      have pos : 0 < n := by positivity
      omega
    | @square r hr =>
      have E : 1 = squareNum r := by
        rw [one_value, square_value hr] at e
        exact_mod_cast e
      have h := hr.two_le
      simp only [squareNum] at E
      exfalso
      have pos : 0 < r^2*(r+1) := by positivity
      omega
    | @cube r hr =>
      have E : 1 = fourNum (r^3) (r^2) := by
        rw [one_value, cube_value hr] at e
        exact_mod_cast e
      have h := hr.two_le
      simp only [fourNum] at E
      exfalso
      have pos : 0 < r^3*(r^3+r^2+1) := by positivity
      omega
    | @semi r t hr ht rt =>
      have E : 1 = fourNum (r*t) t := by
        rw [one_value, semiprime_value hr ht rt] at e
        exact_mod_cast e
      have h := hr.two_le
      have h' := ht.two_le
      simp only [fourNum] at E
      exfalso
      have pos : 0 < r*t*(r*t+t+1) := by positivity
      omega
  | @prime p hp =>
    cases sn with
    | one =>
      have E : m+1 = 1 := by
        rw [prime_value hp, one_value] at e
        exact_mod_cast e
      have h := hp.two_le
      exfalso
      have pos : 0 < m := by positivity
      omega
    | @prime r hr =>
      have E : m+1 = n+1 := by
        rw [prime_value hp, prime_value hr] at e
        exact_mod_cast e
      omega
    | @square r hr =>
      have E : m+1 = squareNum r := by
        rw [prime_value hp, square_value hr] at e
        exact_mod_cast e
      have h := hr.two_le
      exact False.elim (prime_composite_ne hp (n := r^2) (one_lt_pow₀ hr.one_lt (by decide : 2 ≠ 0)) (by omega) E)
    | @cube r hr =>
      have E : m+1 = fourNum (r^3) (r^2) := by
        rw [prime_value hp, cube_value hr] at e
        exact_mod_cast e
      have h := hr.two_le
      have H : 0 < r^3 := by positivity
      exact False.elim (prime_composite_ne hp (n := r^3) (one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)) (by omega) E)
    | @semi r t hr ht rt =>
      have E : m+1 = fourNum (r*t) t := by
        rw [prime_value hp, semiprime_value hr ht rt] at e
        exact_mod_cast e
      have h := hr.two_le
      have h' := ht.two_le
      have H : 0 < r*t := by positivity
      exact False.elim (prime_composite_ne hp (n := r*t) (by nlinarith) (by omega) E)
  | @square p hp =>
    cases sn with
    | one =>
      have E : squareNum p = 1 := by
        rw [square_value hp, one_value] at e
        exact_mod_cast e
      have h := hp.two_le
      simp only [squareNum] at E
      exfalso
      have pos : 0 < p^2*(p+1) := by positivity
      omega
    | @prime r hr =>
      have E : squareNum p = n+1 := by
        rw [square_value hp, prime_value hr] at e
        exact_mod_cast e
      have h := hp.two_le
      exact False.elim (prime_composite_ne hr (n := p^2) (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0)) (by omega) E.symm)
    | @square r hr =>
      have E : squareNum p = squareNum r := by
        rw [square_value hp, square_value hr] at e
        exact_mod_cast e
      exact square_inj E
    | @cube r hr =>
      have E : squareNum p = fourNum (r^3) (r^2) := by
        rw [square_value hp, cube_value hr] at e
        exact_mod_cast e
      exact False.elim (square_cube hp hr E)
    | @semi r t hr ht rt =>
      have E : squareNum p = fourNum (r*t) t := by
        rw [square_value hp, semiprime_value hr ht rt] at e
        exact_mod_cast e
      exact False.elim (square_semiprime hp hr ht rt E)
  | @cube p hp =>
    cases sn with
    | one =>
      have E : fourNum (p^3) (p^2) = 1 := by
        rw [cube_value hp, one_value] at e
        exact_mod_cast e
      have h := hp.two_le
      simp only [fourNum] at E
      exfalso
      have pos : 0 < p^3*(p^3+p^2+1) := by positivity
      omega
    | @prime r hr =>
      have E : fourNum (p^3) (p^2) = n+1 := by
        rw [cube_value hp, prime_value hr] at e
        exact_mod_cast e
      have h := hp.two_le
      have H : 0 < p^3 := by positivity
      exact False.elim (prime_composite_ne hr (n := p^3) (one_lt_pow₀ hp.one_lt (by decide : 3 ≠ 0)) (by omega) E.symm)
    | @square r hr =>
      have E : fourNum (p^3) (p^2) = squareNum r := by
        rw [cube_value hp, square_value hr] at e
        exact_mod_cast e
      exact False.elim (square_cube hr hp E.symm)
    | @cube r hr =>
      have E : fourNum (p^3) (p^2) = fourNum (r^3) (r^2) := by
        rw [cube_value hp, cube_value hr] at e
        exact_mod_cast e
      exact cube_inj E
    | @semi r t hr ht rt =>
      have E : fourNum (p^3) (p^2) = fourNum (r*t) t := by
        rw [cube_value hp, semiprime_value hr ht rt] at e
        exact_mod_cast e
      exact False.elim (cube_semiprime hp hr ht rt E)
  | @semi p q hp hq pq =>
    cases sn with
    | one =>
      have E : fourNum (p*q) q = 1 := by
        rw [semiprime_value hp hq pq, one_value] at e
        exact_mod_cast e
      have h := hp.two_le
      have h' := hq.two_le
      simp only [fourNum] at E
      exfalso
      have pos : 0 < p*q*(p*q+q+1) := by positivity
      omega
    | @prime r hr =>
      have E : fourNum (p*q) q = n+1 := by
        rw [semiprime_value hp hq pq, prime_value hr] at e
        exact_mod_cast e
      have h := hp.two_le
      have h' := hq.two_le
      have H : 0 < p*q := by positivity
      exact False.elim (prime_composite_ne hr (n := p*q) (by nlinarith) (by omega) E.symm)
    | @square r hr =>
      have E : fourNum (p*q) q = squareNum r := by
        rw [semiprime_value hp hq pq, square_value hr] at e
        exact_mod_cast e
      exact False.elim (square_semiprime hr hp hq pq E.symm)
    | @cube r hr =>
      have E : fourNum (p*q) q = fourNum (r^3) (r^2) := by
        rw [semiprime_value hp hq pq, cube_value hr] at e
        exact_mod_cast e
      exact False.elim (cube_semiprime hr hp hq pq E.symm)
    | @semi r t hr ht rt =>
      have E : fourNum (p*q) q = fourNum (r*t) t := by
        rw [semiprime_value hp hq pq, semiprime_value hr ht rt] at e
        exact_mod_cast e
      apply semiprime_inj hp hq hr ht
      simpa only [pairNum, max_eq_right pq.le, max_eq_right rt.le] using E
#print axioms injective_at_most_four
end EngelSmall
