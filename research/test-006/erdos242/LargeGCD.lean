import Mathlib

namespace ErdosStrausOrdered.LargeGCD

private theorem product_small (p g u : ℕ) (large : p<8*g) (small : 2*(g*u)<p) :
    u≤3 := by
  by_contra! h
  nlinarith only [Nat.mul_le_mul_left g (show 4≤u by omega),large,small]

/-- At common divisor greater than p/8 only the first three normalized
inverse axes can occur. -/
theorem inverse_axes (p g a b c : ℕ) (pr : p%24=1) (p6 : 6<p)
    (ap : 0<a) (cp : 0<c) (ab : a<b) (large : p<8*g) (small : 2*(g*(a*c))<p)
    (eq : 4*g*a*b*c=p*(a+b)+c) : (a=1 ∧ c=1) ∨ (a=1 ∧ c=2) ∨ (a=2 ∧ c=1) := by
  have sm := product_small p g (a*c) large small
  have al : a≤3 := (by simpa using Nat.mul_le_mul_left a cp : a≤a*c).trans sm
  have cl : c≤3 := (by simpa using Nat.mul_le_mul_right c ap : c≤a*c).trans sm
  have bounded (h : a*c=3) : b≤2*a := by
    by_contra! u
    have low := Nat.mul_le_mul_left p (show 2*a+1≤b by omega)
    have hi := Nat.mul_lt_mul_of_pos_right large (by omega : 0<b)
    nlinarith only [eq,congrArg (fun z => 4*g*b*z) h,hi,low,cl,p6]
  interval_cases a <;> interval_cases c <;> norm_num at *
  all_goals interval_cases b <;> norm_num at eq <;> omega

/-- Two p-multiples cannot occur in this band. -/
theorem direct_excluded (p g a b c : ℕ) (pr : p%24=1) (ap : 0<a) (cp : 0<c)
    (ab : a<b) (large : p<8*g) (small : 2*(g*(a*b))<p)
    (t : ℕ) (sum : a+b=c*t) (eq : 4*g*a*b=p+t) : False := by
  have sm := product_small p g (a*b) large small
  have bl : b≤3 := (by simpa using Nat.mul_le_mul_right b ap : b≤a*b).trans sm
  have tl : t≤a+b := by rw [sum]; simpa using Nat.mul_le_mul_right t cp
  have al : a≤2 := by omega
  have t5 : t≤5 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases t <;> norm_num at * <;> omega

#print axioms inverse_axes
#print axioms direct_excluded
end ErdosStrausOrdered.LargeGCD
