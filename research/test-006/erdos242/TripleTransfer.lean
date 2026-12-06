import PrimeRange

namespace ErdosStrausOrdered.TripleTransfer

private theorem recover (p x y z s d e : ℕ) (xp : 0<x) (sp : 0<s) (lt : s<p)
    (sh : 4*x=p+s) (dy : s*y=p*x+d) (ez : s*z=p*x+e)
    (de : d*e=(p*x)^2) (ord : d<e) : Sol p x y z := by
  have xy : x<y := by
    by_contra! h
    have := Nat.mul_le_mul_left s h
    have := Nat.mul_lt_mul_of_pos_right lt xp
    omega
  have yz : y<z := by
    by_contra! h
    have := Nat.mul_le_mul_left s h
    omega
  refine ⟨xp,xy,yz,?_⟩
  have eq : s*y*z=p*x*(y+z) := by
    apply Nat.eq_of_mul_eq_mul_left sp
    nlinarith only [congrArg₂ (·*·) dy ez,congrArg (p*x*·) dy,congrArg (p*x*·) ez,de]
  have fr : 4*x*y*z=p*(x*y+x*z+y*z) := by nlinarith only [eq,congrArg (·*(y*z)) sh]
  have pn : p≠0 := by omega
  have yn : y≠0 := by omega
  have zn : z≠0 := by omega
  field_simp [pn,yn,zn,xp.ne']
  norm_cast
  nlinarith only [fr]

/-- The three labeled pairs at a shift dividing p-1. -/
theorem three (p s x k A B d e : ℕ) (pp : p.Prime) (xp : 0<x) (sp : 0<s)
    (lt : s<p) (sh : 4*x=p+s) (pk : p=1+s*k)
    (a : s*A=x+d) (b : s*B=x+e) (de : d*e=x^2) (dp : 0<d) (ord : d<e) :
    Sol p x (p*A) (p*B) ∧
    Sol p x (A+k*x) (p*(B+k*e)) ∧ Sol p x (B+k*x) (p*(A+k*d)) := by
  have epos : 0<e := by omega
  have xlt : x<p := by omega
  have sq : x^2<p^2 := by gcongr
  have eb : e≤x^2 := by
    calc
      e = 1*e := by simp
      _ ≤ d*e := Nat.mul_le_mul_right e dp
      _ = _ := de
  have ed : e<p^2*d := by
    calc
      e < p^2 := lt_of_le_of_lt eb sq
      _ = p^2*1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ dp
  refine ⟨recover p x _ _ s (p*d) (p*e) xp sp lt sh ?_ ?_ ?_ (Nat.mul_lt_mul_of_pos_left ord pp.pos),
    recover p x _ _ s d (p^2*e) xp sp lt sh ?_ ?_ ?_ ?_,
    recover p x _ _ s e (p^2*d) xp sp lt sh ?_ ?_ ?_ ed⟩
  · nlinarith only [congrArg (p*·) a]
  · nlinarith only [congrArg (p*·) b]
  · nlinarith only [congrArg (p^2*·) de]
  · nlinarith only [a,congrArg (·*x) pk]
  · nlinarith only [congrArg (p*·) b,congrArg (·*e*p) pk]
  · nlinarith only [congrArg (p^2*·) de]
  · exact lt_trans ord (lt_of_lt_of_le ed (Nat.mul_le_mul_left _ ord.le))
  · nlinarith only [b,congrArg (·*x) pk]
  · nlinarith only [congrArg (p*·) a,congrArg (·*d*p) pk]
  · nlinarith only [congrArg (p^2*·) de]

#print axioms three
end ErdosStrausOrdered.TripleTransfer
