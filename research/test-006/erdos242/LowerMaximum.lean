import Mathlib

namespace ErdosStrausOrdered.LowerMaximum

/-- If all prime divisors are 1 or 3 modulo eight, the number is too. -/
theorem closed (n : ℕ) (pos : 0<n)
    (allowed : ∀ r, r.Prime → r ∣ n → r%8=1 ∨ r%8=3) :
    n%8=1 ∨ n%8=3 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => decide
  | prime q h => exact allowed q h (dvd_refl q)
  | mul a b ha hb =>
    have A := ha (by by_contra! h; simp [show a = 0 by omega] at pos : 0<a) (fun r hr hd => allowed r hr (dvd_mul_of_dvd_left hd _))
    have B := hb (by by_contra! h; simp [show b = 0 by omega] at pos : 0<b) (fun r hr hd => allowed r hr (dvd_mul_of_dvd_right hd _))
    rw [Nat.mul_mod]
    rcases A with A|A <;> rcases B with B|B <;> rw [A,B] <;> decide

/-- A 5-residue divisor either has a 5-residue prime, or has a
7-residue prime with a complementary factor at least three. -/
theorem small_witness (b : ℕ) (res : b%8=5) :
    ∃ r, r.Prime ∧ r ∣ b ∧ ((r%8=5 ∧ r≤b) ∨ (r%8=7 ∧ 3*r≤b)) := by
  have pos : 0<b := by omega
  by_contra! h
  have good : b%8=1 ∨ b%8=3 := closed b pos (by
    intro r pr rd
    have le := Nat.le_of_dvd pos rd
    have no := h r pr rd
    obtain ⟨k,hk⟩ := rd
    have odd : (r%8)*(k%8)%8=5 := by simpa [hk,Nat.mul_mod] using res
    have alt : ∀ i j : Fin 8, i.val*j.val%8=5 →
        i.val=1 ∨ i.val=3 ∨ i.val=5 ∨ (i.val=7 ∧ j.val=3) := by decide
    rcases alt ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ odd with u|u|u|⟨u,v⟩
    · exact Or.inl u
    · exact Or.inr u
    · exact False.elim ((Nat.not_lt_of_le le) (no.1 u))
    · change k%8=3 at v
      have kk : 3≤k := by omega
      have bb : 3*r≤b := by simpa [hk,Nat.mul_comm] using Nat.mul_le_mul_right r kk
      exact False.elim ((Nat.not_lt_of_le bb) (no.2 u)))
  omega

/-- A 7-residue prime of a multiple of three supplies the divisor 3r. -/
theorem partner (N r : ℕ) (pr : r.Prime) (res : r%8=7) (rd : r ∣ N) (td : 3 ∣ N) :
    3*r ∣ N ∧ (3*r)%8=5 := by
  have rel : Nat.Coprime 3 r := (Nat.coprime_primes (by decide) pr).mpr (by omega)
  exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd rel td rd,by rw [Nat.mul_mod,res]⟩

/-- The hard congruence is automatic for primes above three that are
one less than a primitive sum of two squares. -/
theorem hard_residue (p u v : ℕ) (pr : p.Prime) (big : 3<p)
    (cop : u.Coprime v) (eqn : p+1=u*u+v*v) : p%24=1 := by
  have P (q : ℕ) (h : q.Prime) (lt : q<p) : ¬ q ∣ p :=
    fun d => (Nat.not_lt_of_ge ((Nat.prime_dvd_prime_iff_eq h pr).mp d).ge) lt
  have C (q : ℕ) (h : q.Prime) : ¬ (q ∣ u ∧ q ∣ v) := by
    rintro ⟨a,b⟩
    exact h.not_dvd_one (cop ▸ Nat.dvd_gcd a b)
  have c2 := C 2 (by decide)
  have c3 := C 3 (by decide)
  have p2 := P 2 (by decide) (by omega)
  have p3 := P 3 (by decide) big
  have t := congrArg (·%24) eqn
  have T : ∀ i j : Fin 24,
      ¬ (i.val%2=0 ∧ j.val%2=0) → ¬ (i.val%3=0 ∧ j.val%3=0) →
      let w := (i.val*i.val+j.val*j.val+23)%24
      w%2≠0 → w%3≠0 → w=1 := by decide +kernel
  have e : p%24=(u%24*(u%24)+v%24*(v%24)+23)%24 := by
    change (p+1)%24=(u*u+v*v)%24 at t
    rw [Nat.add_mod (u*u), Nat.mul_mod u u, Nat.mul_mod v v] at t
    omega
  apply (e.trans ?_)
  apply T ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
  all_goals dsimp at *; omega

#print axioms hard_residue
#print axioms closed
#print axioms small_witness
#print axioms partner
end ErdosStrausOrdered.LowerMaximum
