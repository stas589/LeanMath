import OrderedFactors
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Bits

namespace ErdosStrausOrdered.Certificates

def evalBits (m a : ℕ) : List Bool → ℕ
  | [] => 1%m
  | b::bits =>
    let v := evalBits m a bits
    (v*v*(if b then a else 1))%m

def decode : List Bool → ℕ
  | [] => 0
  | b::bits => Nat.bit b (decode bits)

theorem decode_bits (n : ℕ) : decode n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    exact congrArg (Nat.bit b) ih

theorem evalBits_correct (m a : ℕ) (bits : List Bool) :
    (evalBits m a bits : ZMod m) = (a : ZMod m)^decode bits := by
  induction bits with
  | nil => simp [evalBits,decode,ZMod.natCast_mod]
  | cons b bs ih =>
    cases b <;> simp [evalBits,decode,Nat.bit,ZMod.natCast_mod,ih,pow_add,pow_succ,
      two_mul]

def modPower (m a e : ℕ) : ℕ := evalBits m a e.bits

theorem modPower_correct (m a e : ℕ) : (modPower m a e : ZMod m)=(a : ZMod m)^e := by
  simpa [modPower,decode_bits] using evalBits_correct m a e.bits

theorem member_of_prime_dvd_product (fs : List ℕ) (hfs : ∀ l ∈ fs, Nat.Prime l)
    (q : ℕ) (hq : q.Prime) (d : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp at d; exact False.elim (hq.ne_one d)
  | cons p ps ih =>
    rcases hq.dvd_mul.mp d with h|h
    · rcases (Nat.dvd_prime (hfs p (by simp))).1 h with h|h
      · exact False.elim (hq.ne_one h)
      · simp [h]
    · exact List.mem_cons_of_mem _ (ih (fun l hl => hfs l (by simp [hl])) h)

theorem lucas_list (p a : ℕ) (fs : List ℕ) (hp : 1<p)
    (prime : ∀ q ∈ fs, Nat.Prime q) (fac : fs.prod=p-1)
    (top : modPower p a (p-1)=1)
    (tests : ∀ q ∈ fs, modPower p a ((p-1)/q) % p ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [←modPower_correct,top,Nat.cast_one]
  · intro q hq hdiv eqn
    have mem := member_of_prime_dvd_product fs prime q hq (fac ▸ hdiv)
    apply tests q mem
    rw [←modPower_correct] at eqn
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mp
      (show (modPower p a ((p-1)/q) : ZMod p) = (1:ℕ) from by simpa using eqn)
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hp] using h

/-- A negative certificate rules out *all* positive y,z, including equal
ones. This stronger check also matches an unrestricted Egyptian fraction.
The supplied list factors x; p is appended as a known prime. -/
def rejects (p x : ℕ) (known fs : List ℕ) : Bool :=
  let s := 4*x-p
  let b := p*x
  let f := p::fs
  decide (0<s) && decide (fs.prod=x) && fs.all (fun q => known.contains q) &&
    !(residues s (f++f)).any (fun v => (b+v.1)%s==0 && (b+v.2)%s==0)

theorem rejects_sound (p x : ℕ) (known fs : List ℕ) (hp : p.Prime)
    (ps : ∀ q ∈ known, Nat.Prime q) (good : rejects p x known fs=true) :
    ∀ y z : ℕ, 0<y → 0<z → (4/p : ℚ) ≠ 1/x+1/y+1/z := by
  let s := 4*x-p
  let b := p*x
  have h := good
  simp only [rejects,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.contains_iff_mem,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hs,hfs⟩,members⟩,outside⟩ := h
  change 0<s at hs
  have off : 4*x=p+s := by dsimp [s] at *; omega
  have hx : 0<x := by omega
  have pp := hp.pos
  have bp : 0<b := Nat.mul_pos pp hx
  intro y z hy hz eqn
  have eqQ : (s:ℚ)*y*z=(p:ℚ)*x*(y+z) := by
    have ofQ : (4:ℚ)*x=p+s := by exact_mod_cast off
    field_simp at eqn
    nlinarith [congrArg (fun u : ℚ => u*y*z) ofQ]
  have eqn' : s*y*z=b*(y+z) := by dsimp [b]; exact_mod_cast eqQ
  have lower (u v : ℕ) (hu : 0<u) (h : s*u*v=b*(u+v)) : b≤s*u := by
    by_contra! hsmall
    nlinarith [Nat.mul_le_mul_right v hsmall.le,Nat.mul_pos bp hu]
  let d := s*y-b
  let e := s*z-b
  have hd : d+b=s*y := Nat.sub_add_cancel (lower y z hy eqn')
  have he : e+b=s*z := Nat.sub_add_cancel (lower z y hz (by nlinarith [eqn']))
  have prod : d*e=b*b := by
    nlinarith [congrArg (fun u : ℕ => u*(e+b)) hd,congrArg (fun u : ℕ => u*(s*y)) he,
      congrArg (fun u : ℕ => u*b) hd,congrArg (fun u : ℕ => u*b) he,
      congrArg (fun u : ℕ => u*s) eqn']
  let f := p::fs
  have primes : ∀ q ∈ f++f, Nat.Prime q := by
    intro q hq
    have hh : q ∈ f := (List.mem_append.mp hq).elim id id
    rcases List.mem_cons.mp hh with h|h
    · exact h ▸ hp
    · exact ps q (members q h)
  have fp : (f++f).prod=b*b := by simp [f,b,hfs,mul_assoc]
  have mem := (residues_spec s (f++f) primes (d%s) (e%s)).2
    ⟨d,e,prod.trans fp.symm,rfl,rfl⟩
  have dy : (b+d)%s=0 := Nat.mod_eq_zero_of_dvd ⟨y,by omega⟩
  have ez : (b+e)%s=0 := Nat.mod_eq_zero_of_dvd ⟨z,by omega⟩
  have dy' : (b+d%s)%s=0 := by simpa [Nat.add_mod] using dy
  have ez' : (b+e%s)%s=0 := by simpa [Nat.add_mod] using ez
  have present : (residues s (f++f)).any (fun v => (b+v.1)%s==0 && (b+v.2)%s==0)=true :=
    List.any_eq_true.mpr ⟨_,mem,by simp [dy',ez']⟩
  exact Bool.noConfusion (present.symm.trans outside)

def window (p x : ℕ) (known : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | f::fs => rejects p x known f && window p (x+1) known fs

theorem window_sound (p start : ℕ) (known : List ℕ) (fs : List (List ℕ))
    (hp : p.Prime) (ps : ∀ q ∈ known, Nat.Prime q) (test : window p start known fs=true) :
    ∀ x, start≤x → x<start+fs.length →
      ∀ y z : ℕ, 0<y → 0<z → (4/p : ℚ) ≠ 1/x+1/y+1/z := by
  induction fs generalizing start with
  | nil =>
    intro x h₁ h₂
    simp at h₂
    omega
  | cons f fs ih =>
    simp only [window,Bool.and_eq_true] at test
    obtain ⟨one,rest⟩ := test
    intro x h₁ h₂
    by_cases h : start=x
    · subst x
      exact rejects_sound p start known f hp ps one
    · exact ih (start+1) rest x (by omega) (by simp at h₂; omega)

theorem lower_of_positive (p x y z : ℕ) (pp : 0<p) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (eqn : (4/p : ℚ)=1/x+1/y+1/z) : p<4*x := by
  by_contra! h
  have low := Nat.mul_le_mul_right (y*z) h
  have positive := Nat.mul_pos (Nat.mul_pos pp hx) hy
  field_simp at eqn
  norm_cast at eqn
  nlinarith

#print axioms lucas_list
#print axioms window_sound
end ErdosStrausOrdered.Certificates
