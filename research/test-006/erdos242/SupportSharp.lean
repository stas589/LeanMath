import ShortSupport
import Mathlib.RingTheory.ZMod.UnitsCyclic

namespace ErdosStrausOrdered.ShortSupport

/-- On powers of a prime congruent to -4, both witness tests can be
delayed to the midpoint of the multiplicative cycle. -/
theorem power_threshold (s q r k : ℕ) (hq : q.Prime) (hr : 0<r)
    (res : (q:ZMod s) = -4) (ord : orderOf (q:ZMod s)=2*r)
    (mid : (q:ZMod s)^r = -1) : Witness s (q^k) ↔ r≤k := by
  constructor
  · intro w
    by_contra! low
    obtain ⟨a,b,ha,hb,h⟩ := w
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hq).1 ha
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).1 hb
    rcases h with h|h
    · have eq := (ZMod.natCast_eq_zero_iff ..).2 h
      push_cast at eq
      have clash : (q:ZMod s)^i=(q:ZMod s)^(r+j) := by
        rw [pow_add,mid]
        linear_combination eq
      have bad := pow_injOn_Iio_orderOf (x:=(q:ZMod s))
        (show i<orderOf (q:ZMod s) by omega)
        (show r+j<orderOf (q:ZMod s) by omega) clash
      omega
    · have eq := (ZMod.natCast_eq_zero_iff ..).2 h
      push_cast at eq
      have one : (q:ZMod s)^(i+j+1)=1 := by
        rw [pow_succ,pow_add]
        calc
          _ = (q:ZMod s)^i*q^j*(-4) := by rw [←res]
          _ = 1 := by linear_combination -eq
      have dvd := orderOf_dvd_of_pow_eq_one one
      rw [ord] at dvd
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) dvd
  · intro h
    refine ⟨1,q^r,one_dvd _,pow_dvd_pow _ h,Or.inl ?_⟩
    apply (ZMod.natCast_eq_zero_iff ..).1
    push_cast
    rw [mid]
    ring

private theorem three_orders (n : ℕ) :
    orderOf (-4:ZMod (3^(n+1)))=2*3^n ∧ (-4:ZMod (3^(n+1)))^(3^n) = -1 := by
  let s := 3^(n+1)
  have size : 2<s := by
    change 2<3^(n+1)
    rw [pow_succ]
    have : 0<3^n := pow_pos (by decide) _
    omega
  have : Fact (1<s) := ⟨by omega⟩
  have four : orderOf (4:ZMod s)=3^n := by
    rw [show (4:ZMod s)=1+3 by ring]
    exact ZMod.orderOf_one_add_prime (p:=3) (by decide) (by decide) n
  have minus : orderOf (-1:ZMod s)=2 := by
    rw [orderOf_neg_one,ringChar.eq (ZMod s) s,ite_eq_right (by omega)]
  have odd : Odd (3^n) := (by decide : Odd 3).pow
  change orderOf (-4:ZMod s)=_ ∧ (-4:ZMod s)^_ = _
  constructor
  · rw [show (-4:ZMod s)=(-1)*4 by ring,
      (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,minus,four]
    rw [minus,four]
    exact (by decide : Nat.Coprime 2 3).pow_right _
  · rw [odd.neg_pow,←four,pow_orderOf_eq_one]

/-- At every modulus 3^(n+1) the general totient/2 bound is attained
by a prime-power input to the divisor test. This statement concerns the
test on m, without any requirement that 4m-s is prime. -/
theorem three_power_sharp (n T : ℕ) :
    ∃ q, q.Prime ∧ T<q ∧ ∀ k, Witness (3^(n+1)) (q^k) ↔ 3^n≤k := by
  let s := 3^(n+1)
  have pos : 0<s := pow_pos (by decide) _
  have cop : Nat.Coprime 4 s := (by decide : Nat.Coprime 4 3).pow_right _
  have unit : IsUnit (-4:ZMod s) := by
    have := (ZMod.isUnit_iff_coprime 4 s).2 cop
    simpa using this.neg
  have : NeZero s := ⟨pos.ne'⟩
  obtain ⟨q,big,prime,res⟩ := Nat.forall_exists_prime_gt_and_eq_mod unit T
  obtain ⟨o,m⟩ := three_orders n
  exact ⟨q,prime,big,fun k => power_threshold s q _ k prime (pow_pos (by decide) _) res
    (res ▸ o) (res ▸ m)⟩

#print axioms three_power_sharp
end ErdosStrausOrdered.ShortSupport
