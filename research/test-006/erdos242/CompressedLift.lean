import SquareClasses
import Mathlib.NumberTheory.Multiplicity

namespace ErdosStrausOrdered.CompressedLift

/-- A fixed divisor h of 4a²d+1 supplies a polynomial identity on p=-h mod 4ad. -/
theorem divisor_row (p a d h : ℕ) (ap : 0<a) (dp : 0<d) (hp : 0<h)
    (lt : h<p) (hdiv : h ∣ 4*a^2*d+1) (pdiv : 4*a*d ∣ p+h) :
    ∃ c b, Sol p (d*c*a) (d*c*b) (p*d*a*b) ∧ 4*(d*c*a)=p+h := by
  obtain ⟨c,hc⟩ := pdiv
  have cp : 0<c := by by_contra! h; simp [show c=0 by omega] at hc; omega
  have sh : 4*(d*c*a)=p+h := by rw [hc]; ring
  have dv : h ∣ p*a+c := by
    have d1 := dvd_mul_of_dvd_left hdiv c
    have d2 : h ∣ h*a := dvd_mul_right .. 
    have e : (4*a^2*d+1)*c=h*a+(p*a+c) := by
      nlinarith only [congrArg (·*a) hc]
    rw [e] at d1
    exact (Nat.dvd_add_right d2).mp d1
  obtain ⟨b,hb⟩ := dv
  exact ⟨c,b,(SquareClasses.inverse p h d c a b dp cp ap lt sh hb.symm).1,sh⟩

/-- Reverse of the exponent-stretching identity, for N = S²*L.
The resulting restriction only uses the modulus S*L at this prime. -/
theorem compress (p S L A D m n : ℕ) (sp : 0<S) (lp : 0<L) (ap : 0<A) (dp : 0<D)
    (mp : 0<m) (np : 0<n) (eq : 4*D*A*m*n=(S^2*L)*A+m+n) :
    let f := 4*A*D*m-1
    4*(S*A)*(L*D) ∣ p+f → f<p →
      ∃ c b, Sol p ((L*D)*c*(S*A)) ((L*D)*c*b) (p*(L*D)*(S*A)*b) ∧
        4*((L*D)*c*(S*A))=p+f := by
  dsimp only
  intro modp lt
  have mf : 0<A*D*m := by positivity
  have nf : 0<A*D*n := by positivity
  let f := 4*A*D*m-1
  let h := 4*A*D*n-1
  have fm : f+1=4*A*D*m := by dsimp [f]; exact Nat.sub_add_cancel (by nlinarith only [mf])
  have hn : h+1=4*A*D*n := by dsimp [h]; exact Nat.sub_add_cancel (by nlinarith only [nf])
  have fp : 0<f := by nlinarith only [mf,fm]
  apply divisor_row p (S*A) (L*D) f (by positivity) (by positivity) fp lt _ modp
  refine ⟨h,?_⟩
  nlinarith only [congrArg (·*(h+1)) fm,congrArg ((4*A*D*m)*·) hn,
    congrArg (4*A*D*·) eq,fm,hn]

/-- A negative integer -h can be used to construct the lift whenever an
odd power L*S² equals -1 modulo h and 4 divides h+1. -/
theorem negative_shift (p h L S D : ℕ) (hp : 0<h) (lp : 0<L) (sp : 0<S)
    (lt : h<p) (four : h+1=4*D) (order : h ∣ L*S^2+1)
    (modp : (h+1)*L*S ∣ p+h) :
    ∃ c b, Sol p ((L*D)*c*S) ((L*D)*c*b) (p*(L*D)*S*b) ∧
      4*((L*D)*c*S)=p+h := by
  have dp : 0<D := by omega
  apply divisor_row p S (L*D) h sp (by positivity) hp lt _ _
  · have eq : 4*S^2*(L*D)+1 = h*(L*S^2)+(L*S^2+1) := by
      nlinarith only [congrArg (·*(L*S^2)) four]
    rw [eq]
    exact dvd_add (dvd_mul_right ..) order
  · convert modp using 1; rw [four]; ring

/-- The two index-independent compressed progressions with smallest common
period in the new 17² rows. -/
theorem examples (k : ℕ) :
    (∃ c b, Sol (48552*k+8065) (119*c*17) (119*c*b) ((48552*k+8065)*119*17*b)) ∧
    (∃ c b, Sol (48552*k+11089) (119*c*17) (119*c*b) ((48552*k+11089)*119*17*b)) := by
  constructor
  · obtain ⟨c,b,S,_⟩ := compress (48552*k+8065) 17 17 1 7 1 182
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by dsimp; omega) (by dsimp; omega)
    exact ⟨c,b,S⟩
  · obtain ⟨c,b,S,_⟩ := compress (48552*k+11089) 17 17 1 7 182 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by dsimp; omega) (by dsimp; omega)
    exact ⟨c,b,S⟩

/-- Reciprocity gives an odd seed exponent for each negative prime anchor. -/
theorem anchor_seed (L h : ℕ) (oddL : Odd L) (prime : h.Prime) (hr : h%4=3)
    (neg : jacobiSym (-(h:ℤ)) L = -1) : h ∣ L^(h/2)+1 := by
  let : Fact h.Prime := ⟨prime⟩
  have oh : Odd h := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.neg _ oddL] at neg
  have lr := Nat.odd_iff.mp oddL
  have sym : jacobiSym L h = -1 := by
    rcases (show L%4=1 ∨ L%4=3 by omega) with u|u
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four u oh]
      simpa [ZMod.χ₄_nat_one_mod_four u] using neg
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four u hr]
      simpa [ZMod.χ₄_nat_three_mod_four u] using neg
  have pow := legendreSym.eq_pow h (L:ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym,sym] at pow
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast at pow ⊢
  linear_combination -pow

/-- Each extra factor h in the exponent supplies another factor h in N+1. -/
theorem tower (L h w d : ℕ) (prime : h.Prime) (oddh : Odd h) (seed : h ∣ L^w+1) :
    h^(d+1) ∣ L^(w*h^d)+1 := by
  let : Fact h.Prime := ⟨prime⟩
  have co : ¬ h ∣ L^w := by
    intro dv
    have := (Nat.dvd_add_right dv).mp seed
    exact prime.not_dvd_one this
  have M := Nat.emultiplicity_pow_add_pow (p:=h) (x:=L^w) (y:=1) prime oddh seed co (oddh.pow (n:=d))
  rw [one_pow,←pow_mul,prime.emultiplicity_pow_self] at M
  have base : (1:ℕ∞)≤emultiplicity h (L^w+1) := by
    simpa only [Nat.cast_one] using (pow_dvd_iff_le_emultiplicity.mp (by simpa using seed : h^1 ∣ L^w+1))
  rw [pow_dvd_iff_le_emultiplicity,M,Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add base (le_refl _)

theorem direct_pair (N H D C : ℕ) (large : 1<C) (hh : 3≤H)
    (div : H*C=N+1) (four : H+1=4*D) :
    Sol N (D*C) (N*D) (N*D*C) := by
  have dp : 0<D := by omega
  have lt : 1+C<N := by nlinarith only [Nat.mul_le_mul_right C hh,div,large]
  simpa using (SquareClasses.direct N (1+C) D 1 C 1 dp (by decide) large lt
    (by nlinarith only [div,congrArg (·*C) four]) (by simp)).1

theorem inverse_one (N H m C : ℕ) (lt : H<N) (hm : N+H=4*m) (hc : H*C=N+1) :
    Sol N m (m*C) (N*m*C) := by
  have mp : 0<m := by omega
  simpa using (SquareClasses.inverse N H m 1 1 C mp (by decide) (by decide)
    lt (by simpa using hm.symm) (by simpa using hc)).1

theorem inverse_three (N H m : ℕ) (hm : 4*m*H=N+1) (hh : 3≤H) : Sol N (m*(H+1)) (m*(H+1)*H) (N*m*H) := by
  have mp : 0<m := by by_contra! h; simp [show m=0 by omega] at hm
  have lt : 4*m+1<N := by nlinarith only [Nat.mul_le_mul_left (4*m) hh,hm,mp]
  simpa using (SquareClasses.inverse N (4*m+1) m (H+1) 1 H mp (by omega) (by decide)
    lt (by nlinarith only [hm]) (by nlinarith only [hm])).1

#print axioms direct_pair
#print axioms inverse_one
#print axioms inverse_three
#print axioms anchor_seed
#print axioms tower
#print axioms examples
#print axioms divisor_row
#print axioms compress
#print axioms negative_shift
end ErdosStrausOrdered.CompressedLift
