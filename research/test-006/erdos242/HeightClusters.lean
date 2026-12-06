import HeightFactors
import Mathlib.Tactic.Primality

namespace ErdosStrausOrdered.HeightClusters

/-- Extending a factor by a divisor of a separate fixed multiplier. -/
theorem extend_factor (p h R F k r A B : ℕ) (ap : 0<A) (lt : A<B) (hp : 0<h)
    (n : 4*h*p+1=R*F*k) (rd : r ∣ R)
    (af : 4*A=r*F+1) (bf : 4*B=(R/r)*k+1) (square : h ∣ A^2) :
    ∃ x, x*h=A*B ∧ Sol p x (p*A) (p*B) := by
  have div := Nat.div_mul_cancel rd
  have pair : (r*F)*((R/r)*k)=4*h*p+1 := by
    calc
      _ = ((R/r)*r)*F*k := by ring
      _ = _ := by rw [div,n]
  apply (HeightFactors.reconstruct p A B h ap lt hp ?_).2 square
  nlinarith only [congrArg (·*(4*B)) af, congrArg ((r*F+1)*·) bf, af, bf, pair]

theorem example_prime : Nat.Prime 35689321 := by
  primality (cert := .witnesses [
    .lucas { root := 7, primeFactors := [2, 3, 5, 99137] },
    .lucas { root := 3, primeFactors := [2, 1549] },
    .lucas { root := 2, primeFactors := [2, 3, 43] }])
theorem example_clusters :
    (∃ x, Sol 35689321 x (35689321*2729) (35689321*3270)) ∧
    (∃ x, Sol 35689321 x (35689321*2951) (35689321*3024)) ∧
    35689321%24=1 ∧ 400*(3270:ℕ)^2<121*35689321 ∧
    400*(3024:ℕ)^2<121*35689321 := by
  obtain ⟨x,_,hx⟩ := (HeightFactors.reconstruct 35689321 2729 3270 1
    (by decide) (by decide) (by decide) (by decide)).2 (one_dvd _)
  obtain ⟨y,_,hy⟩ := (HeightFactors.reconstruct 35689321 2951 3024 1
    (by decide) (by decide) (by decide) (by decide)).2 (one_dvd _)
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,by decide,by decide,by decide⟩

#print axioms extend_factor
#print axioms example_prime
#print axioms example_clusters
end ErdosStrausOrdered.HeightClusters
