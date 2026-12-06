import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
A fixed-defect progression for Erdős problem 242.
With a = 4k-1, retain the defect d = ax-kn and the denominator kn.
When d divides k², the construction moves n in steps of a.
The application covers n = 55081 + 59880t inside n = 1 mod 24.
-/
namespace Erdos242Lift

theorem certificate (n k a d x z : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hd : 0 < d) (small : d < x) (middle : x < k*n)
    (ha : a+1=4*k) (hx : a*x=k*n+d) (hz : d*z=k*n*x) :
    1 ≤ x ∧ x < k*n ∧ k*n < z ∧
    (4 / n : ℚ) = 1 / x + 1 / (k*n : ℕ) + 1 / z := by
  have hp : 0 < k*n := Nat.mul_pos hk hn
  have ord : k*n < z := by
    by_contra! h
    have le := Nat.mul_le_mul_left d h
    have lt := Nat.mul_lt_mul_of_pos_left small hp
    nlinarith
  refine ⟨by omega, middle, ord, ?_⟩
  have ex : (4*k*x : ℕ) = k*n+d+x := by
    nlinarith [congrArg (fun u : ℕ => u*x) ha]
  have e : 4*k*x*z = k*n*z+x*z+k*n*x := by
    nlinarith [congrArg (fun u : ℕ => u*z) ex]
  have er : (4:ℚ)*k*x*z = k*n*z+x*z+k*n*x := by exact_mod_cast e
  have hxp : 0 < x := by omega
  have hzp : 0 < z := by omega
  push_cast
  field_simp
  nlinarith

theorem lift (n k a d x z b t : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hd : 0 < d) (small : d < x) (middle : x < k*n)
    (ha : a+1=4*k) (hx : a*x=k*n+d) (hz : d*z=k*n*x) (hb : d*b=k*k) :
    ∃ X Y Z : ℕ, 1 ≤ X ∧ X < Y ∧ Y < Z ∧
      (4 / (n+a*t : ℕ) : ℚ) = 1/X + 1/Y + 1/Z := by
  let N := n+a*t
  let X := x+k*t
  let Z := z+(2*b*n+k)*t+b*a*t^2
  refine ⟨X,k*N,Z,certificate N k a d X Z (by dsimp [N]; omega) hk hd
    (by dsimp [X]; omega) ?_ ha ?_ ?_⟩
  · have h : 1 ≤ a := by omega
    have h' : k*t ≤ k*(a*t) := by
      have := Nat.mul_le_mul_right (k*t) h
      nlinarith
    dsimp [X,N]
    nlinarith
  · dsimp [X,N]
    nlinarith
  · dsimp [X,N,Z]
    nlinarith [congrArg (fun u : ℕ => u*k*t) hx,
      congrArg (fun u : ℕ => u*n*t) hb,
      congrArg (fun u : ℕ => u*a*t^2) hb]

theorem hard_residue (t : ℕ) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / (55081+59880*t : ℕ) : ℚ) = 1/x + 1/y + 1/z := by
  rw [show 55081+59880*t = 2686+2495*(21+24*t) by ring]
  exact lift 2686 624 2495 576 672 1955408 676 (21+24*t)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

#print axioms certificate
#print axioms lift
#print axioms hard_residue
end Erdos242Lift
