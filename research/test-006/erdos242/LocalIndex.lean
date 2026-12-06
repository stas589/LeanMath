import SquareClasses

namespace ErdosStrausOrdered.LocalIndex

structure Row where
  a : ℕ
  c : ℕ
  q : ℕ

def good (p period H Q : ℕ) (w : Row) : Bool := decide (
  0<w.a ∧ 0<w.c ∧ 0<w.q ∧ w.q≤Q ∧ w.c*w.a≤H ∧
  4*w.c*w.a ∣ period ∧ w.q ∣ period ∧
  4*w.c*w.a ∣ p+w.q ∧ w.q ∣ p*w.a+w.c)

def nonsquare (p ell : ℕ) : Bool :=
  ((List.range ell).all fun i => decide (i*i%ell ≠ p%ell))

def covers (K ell H Q : ℕ) (rows : List Row) : Prop :=
  ∀ s : Fin ell, nonsquare (K*s.val+1) ell = true →
    rows.any (good (K*s.val+1) (K*ell) H Q) = true

private theorem liftRow (k r period H Q : ℕ) (w : Row) (test : good r period H Q w)
    (lt : Q < period*k+r) :
    ∃ x y z, Sol (period*k+r) x y z ∧ x≤H*Nat.gcd x (Nat.gcd y z) := by
  simp only [good,decide_eq_true_eq] at test
  obtain ⟨ap,cp,qp,qQ,jH,dv,dq,f1,f2⟩ := test
  let p := period*k+r
  have gdiv : 4*w.c*w.a ∣ p+w.q := by
    simpa [p,Nat.add_assoc] using dvd_add (dvd_mul_of_dvd_left dv k) f1
  have bdiv : w.q ∣ p*w.a+w.c := by
    simpa [p,Nat.add_mul,Nat.add_assoc] using
      dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dq k) w.a) f2
  obtain ⟨g,G⟩ := gdiv
  obtain ⟨b,B⟩ := bdiv
  have gp : 0<g := by by_contra! h; simp [show g=0 by omega] at G; omega
  have sh : 4*(g*w.c*w.a)=p+w.q := by rw [G]; ring
  have sol := (SquareClasses.inverse p w.q g w.c w.a b gp cp ap (by dsimp [p]; omega) sh B.symm).1
  refine ⟨_,_,_,sol,?_⟩
  have div : g ∣ Nat.gcd (g*w.c*w.a) (Nat.gcd (g*w.c*b) (p*g*w.a*b)) := by
    apply Nat.dvd_gcd
    · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    · apply Nat.dvd_gcd
      · exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  have bound := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ sol.1) div
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul jH bound

theorem sufficient (K ell H Q p : ℕ) (rows : List Row) (cert : covers K ell H Q rows)
    (ep : 0<ell) (hK : p%K=1) (ns : nonsquare p ell) (large : Q<p) :
    ∃ x y z, Sol p x y z ∧ x≤H*Nat.gcd x (Nat.gcd y z) := by
  let t := p/K
  let s := t%ell
  let r := K*s+1
  have E : p=(K*ell)*(t/ell)+r := by
    have e := Nat.mod_add_div p K
    have f := Nat.mod_add_div t ell
    rw [hK] at e
    dsimp [r,s]
    calc
      p = 1+K*t := e.symm
      _ = 1+K*(t%ell+ell*(t/ell)) := by rw [f]
      _ = _ := by ring
  have modr : p%ell=r%ell := by
    rw [E,show K*ell*(t/ell)=ell*(K*(t/ell)) by ring,Nat.add_mod]
    simp
  have nr : nonsquare r ell := by simpa only [nonsquare,←modr] using ns
  have hit := cert ⟨s,Nat.mod_lt _ ep⟩ nr
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp hit
  rw [E] at large ⊢
  exact liftRow _ _ _ _ _ w hw large

def five : List Row := [⟨1,2,15⟩,⟨2,1,15⟩]
def seven : List Row := [⟨1,1,7⟩,⟨1,2,7⟩,⟨2,1,7⟩]
def eleven : List Row := [⟨1,1,11⟩,⟨1,3,11⟩,⟨3,1,11⟩,⟨9,4,143⟩,⟨4,9,143⟩]
def thirteen : List Row := [⟨1,2,39⟩,⟨2,1,39⟩,⟨1,5,39⟩,⟨5,1,39⟩,⟨2,9,143⟩,⟨9,2,143⟩]

theorem certificates : covers 24 5 2 15 five ∧ covers 24 7 2 7 seven ∧
    covers 1872 11 36 143 eleven ∧ covers 3960 13 18 143 thirteen := by unfold covers; decide +kernel

#print axioms sufficient
#print axioms certificates
end ErdosStrausOrdered.LocalIndex
