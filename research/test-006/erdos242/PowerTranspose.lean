import SquareClasses

namespace ErdosStrausOrdered.PowerTranspose

theorem typeI (T m a b k : ℕ) (tp : 0<T) (mp : 0<m) (ap : 0<a)
    (bp : 0<b) (kp : 0<k) (eq : 4*m*a*b*k=T*(a+b)+k) :
    (4/T : ℚ)=1/(m*a*k)+1/(m*b*k)+1/(T*m*a*b) := by
  field_simp
  norm_cast
  nlinarith only [eq]

theorem typeII (T m A B C : ℕ) (tp : 0<T) (mp : 0<m) (ap : 0<A)
    (bp : 0<B) (cp : 0<C) (eq : 4*m*A*B*C=T*A+B+C) :
    (4/T : ℚ)=1/(m*B*C)+1/(T*m*A*B)+1/(T*m*A*C) := by
  field_simp
  norm_cast
  nlinarith only [eq]

theorem shift_identity (T a b k F m : ℕ) (sum : k*F=a+b)
    (shift : 4*a*b*m=T*F+1) : 4*m*a*b*k=T*(a+b)+k := by
  rw [←sum]
  linear_combination k*shift

theorem complement_identity (T A B C m q : ℕ) (sum : q*C=T*A+B)
    (shift : 4*A*B*m=q+1) : 4*m*A*B*C=T*A+B+C := by
  linear_combination C*shift+sum

theorem stretched_identity (T A D m n f b : ℕ) (ap : 0<A) (dp : 0<D)
    (fm : f+1=4*A*D*m) (bn : b+1=4*A*D*n)
    (prod : f*b=4*A^2*D*T+1) : 4*D*A*m*n=T*A+m+n := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<4*A*D)
  nlinarith only [prod,congrArg (·*(b+1)) fm,congrArg ((4*A*D*m)*·) bn,fm,bn]

theorem quadratic_identity (T c d m n F G : ℕ) (cp : 0<c) (dp : 0<d)
    (fac : F*G=4*c^2*d+1) (fm : T*F+1=4*c*d*m) (gn : G+T=4*c*d*n) :
    4*d*c*m*n=T*(m+c)+n := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<4*c*d)
  nlinarith only [congrArg (T*·) fac,congrArg (·*(G+T)) fm,
    congrArg ((4*c*d*m)*·) gn,fm,gn,congrArg (T*·) fm]

/-- The denominator ratio from the stretched identity is determined even
when the target power TS is higher than the modulus for the root. -/
theorem stretched_root {R : Type*} [CommRing R] (f h m n v : R)
    (fv : f+1=v*m) (hv : h+1=v*n) (inverse : f*h=1)
    (unit : IsUnit v) : f*n=m := by
  apply unit.mul_left_cancel
  calc
    v*(f*n)=f*(v*n) := by ring
    _ = v*m := by rw [←hv,mul_add,inverse,mul_one,←fv,add_comm]

theorem quadratic_root {R : Type*} [CommRing R] (w c d m : R)
    (fm : 4*c*d*m=1) (root : w= -(4*c^2*d)) : w*m= -c := by
  rw [root]
  linear_combination -c*fm

/-- Lift an individual prime-power residue to an ordered decomposition
with fixed shift T*F. The inputs p need not themselves be prime. -/
theorem lift_shift (p T F m a c : ℕ) (ap : 0<a) (cp : 0<c)
    (rel : F.Coprime T) (lt : T*F<p)
    (modulus : 4*c*a*m=T*F+1)
    (away : p ≡ 1 [MOD 4*c*a]) (other : F ∣ p*a+c)
    (digit : T ∣ p*a+c) :
    ∃ g b, Sol p (g*c*a) (g*c*b) (p*g*a*b) ∧ 4*(g*c*a)=p+T*F := by
  have qt : T*F ∣ p*a+c := rel.symm.mul_dvd_of_dvd_of_dvd digit other
  obtain ⟨b,hb⟩ := qt
  have cong := away.add_right (T*F)
  have old : 4*c*a ∣ 1+T*F := ⟨m,by omega⟩
  have dv := (Nat.modEq_zero_iff_dvd.mp (cong.trans (Nat.modEq_zero_iff_dvd.mpr old)))
  obtain ⟨g,hg⟩ := dv
  have gp : 0<g := by by_contra! h; simp [show g=0 by omega] at hg; omega
  have sh : 4*(g*c*a)=p+T*F := by rw [hg]; ring
  exact ⟨g,b,(SquareClasses.inverse p (T*F) g c a b gp cp ap lt sh hb.symm).1,sh⟩

/-- The two index-78 progressions in the fibres 5 and 7 modulo 17. -/
theorem seventeen (n : ℕ) :
    (∃ g b, Sol (121095624*n+5816929) (g*1*78) (g*1*b) ((121095624*n+5816929)*g*78*b) ∧
      4*(g*1*78)=(121095624*n+5816929)+388127) ∧
    (∃ g b, Sol (121095624*n+90433513) (g*78*1) (g*78*b) ((121095624*n+90433513)*g*1*b) ∧
      4*(g*78*1)=(121095624*n+90433513)+388127) := by
  constructor
  · apply lift_shift _ 4913 79 1244 78 1 (by decide) (by decide) (by decide) (by omega) (by decide)
    · change _%312=1%312
      omega
    · omega
    · omega
  · apply lift_shift _ 4913 79 1244 1 78 (by decide) (by decide) (by decide) (by omega) (by decide)
    · change _%312=1%312
      omega
    · omega
    · omega

#print axioms stretched_root
#print axioms quadratic_root
#print axioms seventeen
#print axioms typeI
#print axioms typeII
#print axioms shift_identity
#print axioms complement_identity
#print axioms stretched_identity
#print axioms quadratic_identity
#print axioms lift_shift
end ErdosStrausOrdered.PowerTranspose
