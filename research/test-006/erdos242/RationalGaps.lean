import Mathlib

namespace ErdosStrausOrdered.RationalGaps

/-- An integral tangent-line inequality for the one-multiple branch.
The signed offsets k,l measure errors at the two rational slopes. -/
theorem inverse_gap (p g a b c u v : ℤ)
    (pp : 0<p) (gp : 0<g) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (up : 0<u) (vp : 0<v) (eq : 4*g*a*b*c=p*(a+b)+c) :
    let k := 4*v*(g*a*c)-(u+v)*p
    let l := 4*u*(g*b*c)-(u+v)*p
    0<v*k+u*l ∧ (v*a=u*b ∨ 4*p ≤ u*v*(k-l)^2-4*k*l) := by
  dsimp only
  let k := 4*v*(g*a*c)-(u+v)*p
  let l := 4*u*(g*b*c)-(u+v)*p
  let L := v*k+u*l
  let d := v*a-u*b
  change 0<L ∧ (v*a=u*b ∨ 4*p≤u*v*(k-l)^2-4*k*l)
  have tangent : (a+b)*L=c*((u+v)^2+4*g*d^2) := by
    dsimp [L,k,l,d]
    linear_combination (u+v)^2*eq
  have pos : 0<L := by
    have rhs : 0<c*((u+v)^2+4*g*d^2) := by positivity
    rw [←tangent] at rhs
    exact pos_of_mul_pos_right rhs (by positivity)
  refine ⟨pos,?_⟩
  by_cases same : v*a=u*b
  · exact Or.inl same
  right
  have neq : d≠0 := sub_ne_zero.mpr same
  have dsq : 1≤d^2 := by have := sq_pos_of_ne_zero neq; omega
  have mult : 1≤g*d^2 := by simpa using mul_le_mul (show 1≤g by omega) dsq (by decide : (0:ℤ)≤1) gp.le
  have diff : k-l=4*g*c*d := by dsimp [k,l,d]; ring
  have area : p*L+k*l=4*u*v*g*c^2 := by
    dsimp [L,k,l]
    linear_combination 4*u*v*g*c*eq
  have first := mul_le_mul_of_nonneg_left (show 1≤L by omega) pp.le
  have last := mul_le_mul_of_nonneg_left mult (by positivity : 0≤16*u*v*g*c^2)
  rw [diff]
  nlinarith only [first,last,area]

/-- The arithmetic envelope at the slope one third after the parity and
modulo-three exclusions on r,t. -/
theorem third_envelope (p i r t : ℤ) (nz : i≠0)
    (bands : (t=1 ∧ 15≤r) ∨ (2≤t ∧ 7≤r) ∨ (4≤t ∧ r=3))
    (eq : p*(r*t-4)=12*r*i^2-4*r*i*t-8*i+3*t) :
    11*p≤180*i^2-68*i+3 := by
  let A := 3*(4*i-1)^2
  let B := A+132*i^2
  have sq : 1 ≤ i^2 := by have := sq_pos_of_ne_zero nz; omega
  have a0 : 0≤A := by dsimp [A]; positivity
  have b0 : 132≤B := by dsimp [B]; linarith
  have expand : (180*i^2-68*i+3-11*p)*(r*t-4)=(r-15)*A+(t-1)*(r*B-33) := by
    dsimp [A,B]
    linear_combination -11*eq
  have pos : 0<r*t-4 := by
    rcases bands with ⟨rfl,h⟩|⟨h,j⟩|⟨h,rfl⟩
    · omega
    · nlinarith only [mul_le_mul j h (by decide : (0:ℤ)≤2) (by omega : 0≤r)]
    · omega
  suffices h : 0≤(r-15)*A+(t-1)*(r*B-33) by
    rw [←expand] at h
    linarith [nonneg_of_mul_nonneg_left h pos]
  rcases bands with ⟨rfl,h⟩|⟨h,j⟩|⟨h,rfl⟩
  · simpa using mul_nonneg (sub_nonneg.mpr h) a0
  · have base : 0≤ -8*A+7*B-33 := by
      dsimp [A,B]; nlinarith only [sq,sq_nonneg (i+1)]
    have hi : 0≤r*B-33 := by nlinarith only [mul_le_mul j b0 (by decide : (0:ℤ)≤132) (by omega : 0≤r)]
    nlinarith only [base,mul_nonneg (sub_nonneg.mpr j) a0,
      mul_nonneg (sub_nonneg.mpr j) (show 0≤B by omega),mul_nonneg (sub_nonneg.mpr h) hi]
  · have base : 0≤ -12*A+9*B-99 := by
      dsimp [A,B]; nlinarith only [sq,sq_nonneg (i+1)]
    nlinarith only [base,mul_nonneg (sub_nonneg.mpr h) (show 0≤3*B-33 by omega)]

#print axioms third_envelope
#print axioms inverse_gap
end ErdosStrausOrdered.RationalGaps
