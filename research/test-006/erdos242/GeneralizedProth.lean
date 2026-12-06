import OrderedFactors
import Mathlib.Tactic

namespace ErdosStrausOrdered.GeneralizedProth

def Has (N : ℕ) : Prop := ∃ x y z, Sol N x y z

/-- Sufficient inverse divisor test, also valid at composite inputs. -/
private theorem witness (N x s d e : ℕ) (hs : 0<s) (lt : s<N)
    (shift : 4*x=N+s) (pair : d*e=x^2) (hit : s ∣ 1+4*d) : Has N := by
  have xp : 0<x := by omega
  have dp : 0<d := by
    by_contra! h
    have := pow_pos xp 2
    simp [show d=0 by omega] at pair
    omega
  have xn : x<N := by omega
  have de : e<N^2*d := by
    calc e ≤ d*e := by simpa using Nat.mul_le_mul_right e dp
         _ = x^2 := pair
         _ < N^2 := by gcongr
         _ ≤ N^2*d := by simpa using Nat.mul_le_mul_left (N^2) dp
  obtain ⟨k,hk⟩ := hit
  have dvd₁ : s ∣ N*x+e := by
    apply (ZMod.natCast_eq_zero_iff ..).1
    have a := congrArg (Nat.cast : ℕ → ZMod s) shift
    have b := congrArg (Nat.cast : ℕ → ZMod s) pair
    have c := congrArg (Nat.cast : ℕ → ZMod s) hk
    push_cast at *
    simp at a c
    linear_combination -(x:ZMod s)*a + (e:ZMod s)*c - 4*b
  have dvd₂ : s ∣ N*x+N^2*d := by
    apply (ZMod.natCast_eq_zero_iff ..).1
    have a := congrArg (Nat.cast : ℕ → ZMod s) shift
    have c := congrArg (Nat.cast : ℕ → ZMod s) hk
    push_cast at *
    simp at a c
    linear_combination -(N:ZMod s)*d*a + (N:ZMod s)*x*c
  obtain ⟨y,z,sol⟩ := (fixed_first N x s (by omega) xp hs shift).2
    ⟨e,N^2*d,by nlinarith only [congrArg (·*N^2) pair],de,
    by have := Nat.mul_lt_mul_of_pos_right lt xp; omega,dvd₁,dvd₂⟩
  exact ⟨x,y,z,sol⟩

private theorem scale (N q : ℕ) (np : 0<N) (dv : q ∣ N) (sol : Has q) : Has N := by
  obtain ⟨k,rfl⟩ := dv
  have kp := Nat.pos_of_mul_pos_left np
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := sol
  refine ⟨x*k,y*k,z*k,Nat.mul_pos hx kp,Nat.mul_lt_mul_of_pos_right hy kp,
    Nat.mul_lt_mul_of_pos_right hz kp,?_⟩
  simp only [Nat.cast_mul, ← div_div, eq, add_div]

private theorem mod_seven (N : ℕ) (bound : 7<N) (four : N%4=1) (seven : N%7=6) : Has N := by
  let x := (N+7)/4
  have sh : 4*x=N+7 := by dsimp [x]; omega
  exact witness N x 7 x x (by decide) bound sh (by ring) (by omega)

private theorem mod_five (N : ℕ) (bound : 7<N) (four : N%4=1) (five : N%5=3) : Has N := by
  let m := (N+7)/20
  have sh : 20*m=N+7 := by dsimp [m]; omega
  exact witness N (5*m) 7 5 (5*m^2) (by decide) bound (by omega) (by ring) (by decide)

private theorem eleven_table : ∀ w : ZMod 11,
    2*(w+1)≠0 → 2*(w+1)≠2 → 2*(w+1)≠ -2 →
    let a := 2*w^2+6*w+5
    let b := 2*w^2+2*w+1
    1+4*a=0 ∨ 1+4*b=0 ∨ 1+4*(3*a*b)=0 ∨
    1+4*(9*a^2*b)=0 ∨ 1+4*(9*a*b^2)=0 := by decide

private theorem sophie (u w : ℕ) (uw : u=2*(w+1))
    (ok : (u:ZMod 11)≠0 ∧ (u:ZMod 11)≠2 ∧ (u:ZMod 11)≠ -2) :
    Has (3*u^4+1) := by
  let a := 2*w^2+6*w+5
  let b := 2*w^2+2*w+1
  let N := 3*u^4+1
  let x := 3*a*b
  have sh : 4*x=N+11 := by dsimp [x,N,a,b]; rw [uw]; ring
  have bound : 11<N := by
    dsimp [N]
    have low : 2≤u := by omega
    have := Nat.pow_le_pow_left low 4
    omega
  have u' : (u:ZMod 11)=2*((w:ZMod 11)+1) := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 11) uw
  rw [u'] at ok
  have t := eleven_table w ok.1 ok.2.1 ok.2.2
  have cert (d e : ℕ) (pair : d*e=x^2) (h : 1+4*(d:ZMod 11)=0) : Has N :=
    witness N x 11 d e (by decide) bound sh pair ((ZMod.natCast_eq_zero_iff ..).1 (by push_cast; exact h))
  rcases t with h|h|h|h|h
  · exact cert a (9*a*b^2) (by dsimp [x]; ring) (by dsimp [a]; push_cast; exact h)
  · exact cert b (9*a^2*b) (by dsimp [x]; ring) (by dsimp [b]; push_cast; exact h)
  · exact cert x x (by ring) (by dsimp [x,a,b]; push_cast; exact h)
  · exact cert (9*a^2*b) b (by dsimp [x]; ring) (by dsimp [a,b]; push_cast; exact h)
  · exact cert (9*a*b^2) a (by dsimp [x]; ring) (by dsimp [a,b]; push_cast; exact h)

private theorem period {R : Type*} [Monoid R] (a : R) (k : ℕ) (h : a^30=1) :
    a^k=a^(k%30) := by
  calc a^k = a^(k%30+30*(k/30)) := by rw [Nat.mod_add_div]
       _ = _ := by rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem cover_table : ∀ r : Fin 30,
    (let u := (2:ZMod 11)^(r:ℕ); u≠0 ∧ u≠2 ∧ u≠ -2) ∨
    3*(16:ZMod 7)^(r:ℕ)+1=0 ∨ 3*(16:ZMod 7)^(r:ℕ)+1=6 ∨
    3*(16:ZMod 61)^(r:ℕ)+1=0 := by decide

private def base (j : ℕ) := 46970*j+2

private theorem base_mod (j q : ℕ) (zero : (46970:ZMod q)=0) :
    (base j : ZMod q)=2 := by dsimp [base]; push_cast; rw [zero]; simp

private theorem even_case (j k : ℕ) (hk : 0<k) : Has (3*(base j^k)^4+1) := by
  let b := base j
  let u := b^k
  let N := 3*u^4+1
  have base₂ : b=2*(23485*j+1) := by dsimp [b,base]; ring
  obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let m := (23485*j+1)*b^k'
  have mp : 0<m := by
    dsimp [m]
    have bp : 0<b := by omega
    positivity
  have um : u=2*((m-1)+1) := by
    rw [Nat.sub_add_cancel mp]; dsimp [u,m]; rw [pow_succ]; nlinarith only [congrArg (b^k'*·) base₂]
  have four : N%4=1 := by dsimp [N]; rw [um]; ring_nf; omega
  have large : 7<N := by
    dsimp [N]
    have low : 2≤u := by omega
    have := Nat.pow_le_pow_left low 4
    omega
  let r : Fin 30 := ⟨(k'+1)%30,Nat.mod_lt _ (by decide)⟩
  have u₁ : (u:ZMod 11)=(2:ZMod 11)^(r:ℕ) := by
    dsimp [u,b,r]; push_cast; rw [base_mod j 11 (by decide)]; exact period (2:ZMod 11) _ (by decide)
  have input {q : ℕ} (a : (b:ZMod q)^4=16) (per : (16:ZMod q)^30=1) :
      (N:ZMod q)=3*(16:ZMod q)^(r:ℕ)+1 := by
    dsimp [N,u,r]; push_cast
    rw [← pow_mul, Nat.mul_comm (k'+1) 4, pow_mul, a, period _ _ per]
  have n₇ := input (q:=7) (by dsimp [b]; rw [base_mod j _ (by decide)]; decide) (by decide)
  have n₆₁ := input (q:=61) (by dsimp [b]; rw [base_mod j _ (by decide)]; decide) (by decide)
  rcases cover_table r with ok|h|h|h
  · exact sophie u (m-1) um (u₁ ▸ ok)
  · apply scale N 7 (by omega) ((ZMod.natCast_eq_zero_iff ..).1 (n₇.trans h))
    exact ⟨2,15,210,by norm_num [Sol]⟩
  · apply mod_seven N large four
    exact (ZMod.natCast_eq_natCast_iff N 6 7).1 (n₇.trans h)
  · apply scale N 61 (by omega) ((ZMod.natCast_eq_zero_iff ..).1 (n₆₁.trans h))
    exact ⟨16,326,159088,by norm_num [Sol]⟩

/-- Every input in this two-parameter family has strictly ordered positive denominators. -/
theorem all_bases (j n : ℕ) : Has (3*(46970*j+2)^(2*n)+1) := by
  change Has (3*(base j)^(2*n)+1)
  rcases Nat.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
  · by_cases zero : k=0
    · subst k; simp at h; subst n; exact ⟨2,3,6,by norm_num [Sol]⟩
    rw [show 2*n=k*4 by omega,pow_mul]
    exact even_case j k (Nat.pos_of_ne_zero zero)
  · let b := base j
    let N := 3*b^(2*n)+1
    have b₂ : b=2*(23485*j+1) := by dsimp [b,base]; ring
    have pos : 1≤n := by omega
    have eq : b^(2*n)=b^2*b^(2*(n-1)) := by rw [←pow_add]; congr 1; omega
    have four : N%4=1 := by dsimp [N]; rw [eq,b₂]; ring_nf; omega
    have large : 7<N := by
      dsimp [N]; have bb : 2≤b := by omega
      have := Nat.pow_le_pow_left bb (2*n)
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤2*n by omega)
      omega
    have five : N%5=3 := by
      change N ≡ 3 [MOD 5]
      apply (ZMod.natCast_eq_natCast_iff ..).1
      dsimp [N,b]; push_cast; rw [base_mod j 5 (by decide)]
      rw [show 2*n=4*k+2 by omega,pow_add,pow_mul]
      rw [show (2:ZMod 5)^4=1 by decide,one_pow,one_mul]; decide
    exact mod_five N large four five

theorem proth (n : ℕ) : ∃ x y z, Sol (3*4^n+1) x y z := by
  have h := all_bases 0 n
  simpa [Has,pow_mul] using h

private theorem mod_five_two (N : ℕ) (bound : 3<N) (four : N%4=1) (five : N%5=2) : Has N := by
  let m := (N+3)/20
  have sh : 20*m=N+3 := by dsimp [m]; omega
  exact witness N (5*m) 3 5 (5*m^2) (by decide) bound (by omega) (by ring) (by decide)

/-- Every exponent, including zero and odd exponents, is permitted. -/
theorem all_exponents (j m : ℕ) : Has (3*(46970*j+2)^m+1) := by
  let b := base j
  let N := 3*b^m+1
  change Has N
  rcases Nat.even_or_odd m with ⟨k,h⟩|⟨k,h⟩
  · have eq : m=2*k := by omega
    simpa [N,b,base,eq] using all_bases j k
  · have bp : 2≤b := by dsimp [b,base]; omega
    have low : 1≤m := by omega
    have large : 3<N := by
      dsimp [N]
      have := Nat.pow_le_pow_right (by omega : 0<b) low
      simp only [pow_one] at this
      omega
    by_cases one : m=1
    · have z : (N:ZMod 7)=0 := by
        dsimp [N,b]; push_cast; rw [one,pow_one,base_mod j 7 (by decide)]; decide
      exact scale N 7 (by omega) ((ZMod.natCast_eq_zero_iff ..).1 z) ⟨2,15,210,by norm_num [Sol]⟩
    have eq : b^m=b^2*b^(m-2) := by rw [←pow_add]; congr 1; omega
    have base₂ : b=2*(23485*j+1) := by dsimp [b,base]; ring
    have four : N%4=1 := by dsimp [N]; rw [eq,base₂]; ring_nf; omega
    have red : (N:ZMod 5)=3*(2:ZMod 5)^(m%4)+1 := by
      dsimp [N,b]; push_cast; rw [base_mod j 5 (by decide)]
      conv_lhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul,
        show (2:ZMod 5)^4=1 by decide,one_pow,mul_one]
    have alts : m%4=1 ∨ m%4=3 := by omega
    rcases alts with one'|three
    · have z : (N:ZMod 5)=2 := red.trans (by rw [one']; decide)
      exact mod_five_two N large four ((ZMod.natCast_eq_natCast_iff N 2 5).1 z)
    · have z : (N:ZMod 5)=0 := red.trans (by rw [three]; decide)
      exact scale N 5 (by omega) ((ZMod.natCast_eq_zero_iff ..).1 z)
        ⟨2,4,20,by norm_num [Sol]⟩

theorem three_times_power_of_two (m : ℕ) : ∃ x y z, Sol (3*2^m+1) x y z := by
  simpa [Has] using all_exponents 0 m

#print axioms all_exponents
#print axioms three_times_power_of_two
#print axioms all_bases
#print axioms proth
end ErdosStrausOrdered.GeneralizedProth
