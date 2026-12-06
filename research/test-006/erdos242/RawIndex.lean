import PrimeRange

namespace ErdosStrausOrdered.RawIndex

/-- A common scale g gives a small-index divisor test without an assumed
parametrization. The scale need not be the full gcd. -/
theorem necessary (p j g u v : ℕ) (hp : p.Prime) (p2 : 2<p)
    (sol : Sol p (g*j) (g*u) (g*v)) :
    ∃ q d : ℕ, 0<q ∧ q<p ∧ 0<d ∧ d ∣ j^2 ∧ 4*j ∣ p+q ∧
      (q ∣ p*j+d ∨ (d<j ∧ q ∣ j+d)) := by
  have half := first_below_half _ _ _ _ hp p2 sol
  obtain ⟨xp,xy,yz,fr⟩ := sol
  have gp : 0<g := by by_contra! h; simp [show g=0 by omega] at xp
  have jp : 0<j := by by_contra! h; simp [show j=0 by omega] at xp
  have ju := Nat.lt_of_mul_lt_mul_left xy
  have uv := Nat.lt_of_mul_lt_mul_left yz
  have up : 0<u := by omega
  have vp : 0<v := by omega
  have pp := hp.pos
  have gj : j≤g*j := by simpa using Nat.mul_le_mul_right j gp
  have jp' : j<p := by omega
  have eq : 4*g*j*u*v=p*(j*u+j*v+u*v) := by
    field_simp at fr
    norm_cast at fr
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<g^2)
    nlinarith only [fr]
  have low : p<4*g*j := by
    by_contra! h
    nlinarith only [eq,Nat.mul_le_mul_right (u*v) h, Nat.mul_pos pp (Nat.mul_pos jp up),
      Nat.zero_le (p*j*v)]
  let q := 4*g*j-p
  have eq4 : 4*g*j=p+q := by dsimp [q]; omega
  have qp : 0<q := by dsimp [q]; omega
  have qlt : q<p := by nlinarith only [eq4,half]
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt qp qlt)).symm
  have rel : q*u*v=p*j*(u+v) := by nlinarith only [eq,congrArg (·*(u*v)) eq4]
  have pos : p*j<q*u := by
    by_contra! h
    nlinarith only [rel,Nat.mul_le_mul_right v h,Nat.mul_pos (Nat.mul_pos pp jp) up]
  let D := q*u-p*j
  let E := q*v-p*j
  have dpos : 0<D := by dsimp [D]; omega
  have du : p*j+D=q*u := by dsimp [D]; omega
  have ev : p*j+E=q*v := by dsimp [E]; have := Nat.mul_lt_mul_of_pos_left uv qp; omega
  have de : D<E := by have := Nat.mul_lt_mul_of_pos_left uv qp; omega
  have prod : D*E=(p*j)^2 := by
    nlinarith only [congrArg (·*(q*v)) du,congrArg ((p*j+D)*·) ev,
      congrArg (q*·) rel,congrArg ((p*j)*·) du,congrArg ((p*j)*·) ev]
  have dlt : D<p*j := by
    by_contra! h
    nlinarith only [prod,Nat.mul_lt_mul_of_pos_left de dpos,Nat.mul_le_mul h h]
  have shift : 4*j ∣ p+q := ⟨g,by rw [←eq4]; ring⟩
  by_cases pd : p ∣ D
  · obtain ⟨d,hd⟩ := pd
    have dltj : d<j := Nat.lt_of_mul_lt_mul_left (hd ▸ dlt)
    have dpos' : 0<d := by by_contra! h; simp [hd,show d=0 by omega] at dpos
    have co := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dpos' (by omega : d<p))).symm
    have dd : d ∣ p*j^2 := by
      refine ⟨E,Nat.eq_of_mul_eq_mul_left pp ?_⟩
      nlinarith only [prod,congrArg (·*E) hd]
    refine ⟨q,d,qp,qlt,dpos',co.dvd_of_dvd_mul_left dd,shift,Or.inr ⟨dltj,?_⟩⟩
    exact cop.dvd_of_dvd_mul_left (show q ∣ p*(j+d) from ⟨u,by rw [Nat.mul_add,←hd,du]⟩)
  · have co := (hp.coprime_iff_not_dvd.mpr pd).symm.pow_right 2
    have dd : D ∣ p^2*j^2 := ⟨E,by rw [prod,mul_pow]⟩
    exact ⟨q,D,qp,qlt,dpos,co.dvd_of_dvd_mul_left dd,shift,Or.inl ⟨u,du⟩⟩

/-- Conversely the short divisor test constructs a solution with that
common scale. Taking the first successful j gives the exact normalized index. -/
theorem scale_iff (p j : ℕ) (hp : p.Prime) (p2 : 2<p) (jp : 0<j) (lt : j<p) :
    (∃ g u v, Sol p (g*j) (g*u) (g*v)) ↔
    ∃ q d : ℕ, 0<q ∧ q<p ∧ 0<d ∧ d ∣ j^2 ∧ 4*j ∣ p+q ∧
      (q ∣ p*j+d ∨ (d<j ∧ q ∣ j+d)) := by
  constructor
  · rintro ⟨g,u,v,S⟩
    exact necessary _ _ _ _ _ hp p2 S
  rintro ⟨q,d,qp,qlt,dp,⟨e,he⟩,⟨g,hg⟩,branch⟩
  have pp := hp.pos
  have gp : 0<g := by by_contra! h; simp [show g=0 by omega] at hg; omega
  have ep : 0<e := by by_contra! h; simp [show e=0 by omega] at he; nlinarith [jp]
  have dl : d≤j^2 := Nat.le_of_dvd (pow_pos jp 2) ⟨e,he⟩
  have cq := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt qp qlt)).symm
  have cj : q.Coprime j := by
    apply Nat.coprime_of_dvd
    intro r pr rq rj
    have rd : r ∣ p+q := hg ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right rj _) _
    have rp := (Nat.dvd_add_left (rq)).mp rd
    have rr := (Nat.prime_dvd_prime_iff_eq pr hp).mp rp
    have := Nat.le_of_dvd jp rj
    omega
  have C := cq.mul_right cj
  obtain ⟨D,E,prod,small,dvdD⟩ : ∃ D E : ℕ, D*E=(p*j)^2 ∧ D<p*j ∧ q ∣ p*j+D := by
    rcases branch with h|⟨dj,h⟩
    · exact ⟨d,p^2*e,by nlinarith only [congrArg (p^2*·) he],
        by nlinarith only [dl,Nat.mul_lt_mul_of_pos_right lt jp],h⟩
    · refine ⟨p*d,p*e,by nlinarith only [congrArg (p^2*·) he],Nat.mul_lt_mul_of_pos_left dj pp,?_⟩
      simpa only [Nat.mul_add] using dvd_mul_of_dvd_right h p
  have cd := C.pow_right 2
  have CD : q.Coprime D := cd.coprime_dvd_right (show D ∣ (p*j)^2 from ⟨E,prod.symm⟩)
  have dvdE : q ∣ p*j+E := by
    apply CD.dvd_of_dvd_mul_left
    have := dvd_mul_of_dvd_left dvdD (p*j)
    convert this using 1; nlinarith only [prod]
  obtain ⟨u,hu⟩ := dvdD
  obtain ⟨v,hv⟩ := dvdE
  have epair : D<E := by
    by_contra! bad
    nlinarith only [prod,Nat.mul_le_mul_left D bad,Nat.mul_self_lt_mul_self small]
  have ju : j<u := by
    by_contra! bad
    nlinarith only [hu,Nat.mul_le_mul_left q bad,Nat.mul_lt_mul_of_pos_right qlt jp,Nat.zero_le D]
  have uv : u<v := by
    by_contra! bad
    nlinarith only [hu,hv,epair,Nat.mul_le_mul_left q bad]
  have rel : q*u*v=p*j*(u+v) := by
    apply Nat.eq_of_mul_eq_mul_left qp
    nlinarith only [prod,congrArg (·*(q*v)) hu,congrArg ((p*j+D)*·) hv,
      congrArg ((p*j)*·) hu,congrArg ((p*j)*·) hv]
  refine ⟨g,u,v,by positivity,Nat.mul_lt_mul_of_pos_left ju gp,Nat.mul_lt_mul_of_pos_left uv gp,?_⟩
  have up : 0<u := by omega
  have vp : 0<v := by omega
  field_simp
  norm_cast
  nlinarith only [congrArg (·*(g^2*u*v)) hg,congrArg (g^2*·) rel]

#print axioms scale_iff
#print axioms necessary
end ErdosStrausOrdered.RawIndex
