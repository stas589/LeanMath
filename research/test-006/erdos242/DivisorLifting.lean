import TwoTargets
import CertificateCore
import Mathlib.Tactic.NormNum.Prime

namespace ErdosStrausOrdered.Lifting

/-- All m lifts of a unit divisor residue are available by varying one
prime exponent when m divides t and the first increment is a unit mod m. -/
theorem lift_affine (t m h d u c : ℕ) (mp : 0<m) (mt : m ∣ t)
    (unit : (c*d*h).Coprime m) (base : t ∣ u+c*d) :
    ∃ i<m, t*m ∣ u+c*(d*(1+t*h)^i) := by
  let : NeZero m := ⟨by omega⟩
  let a := ZMod.unitOfCoprime (c*d*h) unit
  obtain ⟨k,hk⟩ := base
  let b : ZMod m := -(k:ZMod m)*(a⁻¹ : (ZMod m)ˣ)
  let i := b.val
  have bi : (i:ZMod m)=b := ZMod.natCast_zmod_val b
  have dv : m ∣ k+c*d*h*i := by
    apply (ZMod.natCast_eq_zero_iff ..).1
    have e : (c:ZMod m)*d*h=(a:ZMod m) := by simp [a]
    push_cast
    rw [e,bi]
    simp [b,mul_left_comm]
  have zero : ((t:ZMod (t*m))^2)=0 := by
    have eq := (ZMod.natCast_eq_zero_iff (t^2) (t*m)).2 (by simpa [pow_two] using Nat.mul_dvd_mul_left t mt)
    simpa using eq
  have powers (j : ℕ) : (1+(t:ZMod (t*m))*h)^j=1+t*h*(j:ZMod (t*m)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,ih,Nat.cast_succ]
      linear_combination (h:ZMod (t*m))^2*j*zero
  refine ⟨i,b.val_lt,?_⟩
  have div : t*m ∣ t*(k+c*d*h*i) := Nat.mul_dvd_mul_left t dv
  have e := (ZMod.natCast_eq_zero_iff ..).2 div
  have eq := congrArg (Nat.cast : ℕ → ZMod (t*m)) hk
  apply (ZMod.natCast_eq_zero_iff ..).1
  push_cast at *
  rw [powers]
  linear_combination e + eq

/-- Exact reduction of one linear divisor test to the smaller modulus.
The coefficients u,c stay fixed, including u=x for the first branch. -/
theorem affine_iff (t m h q v x u c : ℕ) (mp : 0<m) (mt : m ∣ t)
    (prime : q.Prime) (seed : q=1+t*h) (copies : q^v ∣ x) (width : m≤2*v+1)
    (uc : c.Coprime m) (ux : x.Coprime m) (uh : h.Coprime m) :
    (∃ d : ℕ, d ∣ x^2 ∧ t*m ∣ u+c*d) ↔ ∃ d : ℕ, d ∣ x^2 ∧ t ∣ u+c*d := by
  constructor
  · rintro ⟨d,hd,dv⟩
    exact ⟨d,hd,(dvd_mul_right ..).trans dv⟩
  · rintro ⟨D,hD,base⟩
    obtain ⟨z,xz⟩ := copies
    have split : x^2=q^(2*v)*z^2 := by rw [xz,mul_pow,←pow_mul,Nat.mul_comm v 2]
    rw [split] at hD
    obtain ⟨e,d,he,hd,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hD
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow prime).1 he
    have dunit := (ux.pow_left 2).coprime_dvd_left (hd.trans (split ▸ dvd_mul_left ..))
    have mod : (q:ZMod t)=1 := by simp [seed]
    have base' : t ∣ u+c*d := by
      have hh := (ZMod.natCast_eq_zero_iff ..).2 base
      apply (ZMod.natCast_eq_zero_iff ..).1
      simpa [mod] using hh
    obtain ⟨i,hi,win⟩ := lift_affine t m h d u c mp mt ((uc.mul_left dunit).mul_left uh) base'
    refine ⟨d*q^i,?_,by simpa only [←seed] using win⟩
    rw [split,mul_comm d]
    exact Nat.mul_dvd_mul (pow_dvd_pow q (by omega)) hd

def Pass (x t : ℕ) : Prop := ∃ d : ℕ, d ∣ x^2 ∧ (t ∣ x+d ∨ t ∣ 1+4*d)

/-- Both types of Erdos–Straus divisor witness lift. -/
theorem pass_iff (t m h q v x : ℕ) (mp : 0<m) (mt : m ∣ t) (prime : q.Prime)
    (seed : q=1+t*h) (copies : q^v ∣ x) (width : m≤2*v+1)
    (four : Nat.Coprime 4 m) (ux : x.Coprime m) (uh : h.Coprime m) :
    Pass x (t*m) ↔ Pass x t := by
  have eq (s : ℕ) : Pass x s ↔ (∃ d : ℕ, d ∣ x^2 ∧ s ∣ x+1*d) ∨
      (∃ d : ℕ, d ∣ x^2 ∧ s ∣ 1+4*d) := by
    simp only [one_mul]
    unfold Pass
    constructor
    · rintro ⟨d,hd,h|h⟩
      · exact Or.inl ⟨d,hd,h⟩
      · exact Or.inr ⟨d,hd,h⟩
    · rintro (⟨d,hd,h⟩|⟨d,hd,h⟩)
      · exact ⟨d,hd,Or.inl h⟩
      · exact ⟨d,hd,Or.inr h⟩
  rw [eq,eq,affine_iff t m h q v x x 1 mp mt prime seed copies width (by simp) ux uh,
    affine_iff t m h q v x 1 4 mp mt prime seed copies width four ux uh]

/-- Each layer needs a single prime divisor with the indicated first
nonzero ternary digit; no multiplicity hypothesis on it is needed. -/
theorem ternary_tower (x n : ℕ) (ux : x.Coprime 3)
    (layers : ∀ i<n, ∃ q h : ℕ, q.Prime ∧ q ∣ x ∧ q=1+3^(i+1)*h ∧ h.Coprime 3) :
    Pass x (3^(n+1)) ↔ Pass x 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨q,h,hq,dx,eq,hu⟩ := layers n (by omega)
    rw [pow_succ (3:ℕ) (n+1),
      pass_iff (3^(n+1)) 3 h q 1 x (by decide)
        (dvd_pow_self _ (by omega)) hq eq (by simpa using dx) (by decide) (by decide) ux hu]
    exact ih (fun i hi => layers i (by omega))

theorem prime_tower (p x n : ℕ) (hp : p.Prime) (small : 3^(n+1)<p)
    (shift : 4*x=p+3^(n+1)) (ux : x.Coprime 3)
    (layers : ∀ i<n, ∃ q h : ℕ, q.Prime ∧ q ∣ x ∧ q=1+3^(i+1)*h ∧ h.Coprime 3) :
    (∃ y z, Sol p x y z) ↔ Pass x 3 := by
  have large : 2<3^(n+1) := by
    have := Nat.one_le_pow n 3 (by decide)
    rw [pow_succ]
    omega
  exact (two_targets p x _ hp large small shift).trans (ternary_tower x n ux layers)

/-- The maximum eight nontrivial factors at a first failure modulo 27
actually occur at a hard prime. The modulus-9 test keeps the same x. -/
theorem extremal_27 :
    Nat.Prime 177156073 ∧ 177156073%24=1 ∧ 4*44289025=177156073+27 ∧
    44289025=5^2*11^6 ∧ Pass 44289025 9 ∧
    ¬ ∃ y z, Sol 177156073 44289025 y z := by
  have hp : Nat.Prime 177156073 := by norm_num
  refine ⟨hp,rfl,rfl,rfl,⟨11,by decide,Or.inl (by decide)⟩,?_⟩
  rintro ⟨y,z,sol⟩
  obtain ⟨xp,xy,yz,eq⟩ := sol
  exact Certificates.rejects_sound _ _ [5,11] [5,5,11,11,11,11,11,11] hp
    (by simp; norm_num) (by decide) y z (by omega) (by omega) eq

#print axioms extremal_27
#print axioms prime_tower
#print axioms pass_iff
#print axioms lift_affine
end ErdosStrausOrdered.Lifting
