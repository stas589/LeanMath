import RawIndex
import CertificateCore
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.LegendreSymbol

namespace ErdosStrausOrdered.IndexCounterexamples

abbrev Factors := ℕ → ℕ → List ℕ

private def known : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 59, 73, 79, 89, 97, 127, 137, 149, 151, 157, 197, 199, 223, 257, 283, 313, 409, 439, 571, 659, 677, 829, 857, 941, 971, 1381, 3803, 3821, 4463, 4969, 11251, 11897, 12781, 14321, 15331, 18149, 19141, 21247, 23677, 23971, 26993, 29443, 38609, 39509, 43151, 52529, 65119, 73471, 75037, 96053, 120851, 132229, 187513, 230647, 278947, 365419, 467651, 498761, 648779, 658873, 973169, 1114987, 1849021, 1981093, 2641459, 2905031, 3260749, 3741113, 3912899, 5242673, 6847573, 7101187, 9245101, 9245107, 10771463, 14748619, 14792161, 18490207, 38346409, 42974423, 55470607, 83361757, 95866021, 95866027, 127821361, 170428481, 191732053, 766928167]

set_option maxRecDepth 100000 in
private theorem support : ∀ r ∈ known, Nat.Prime r := by
  simp only [known,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  repeat' constructor <;> norm_num

def validates (p j d : ℕ) (fs : List ℕ) : Bool :=
  let m := 4*j
  fs.prod == p*j+d && fs.all (fun r => known.contains r) &&
    (residues m fs).all (fun v => (p+v.1)%m != 0)

def certified (p : ℕ) (table : Factors) : Prop :=
  ∀ j : Fin 14, 0<j.val → ∀ d ∈ (List.range (j.val^2+1)), 0<d → d ∣ j.val^2 →
    validates p j.val d (table j.val d) = true ∧
    (d<j.val → ∀ q : Fin 27, q.val ∣ j.val+d → ¬ 4*j.val ∣ p+q.val)

theorem lower (p x y z : ℕ) (hp : p.Prime) (p2 : 2<p) (sol : Sol p x y z)
    (table : Factors) (cert : certified p table) : 14*Nat.gcd x (Nat.gcd y z)≤x := by
  let g := Nat.gcd x (Nat.gcd y z)
  have gd : g ∣ Nat.gcd y z := Nat.gcd_dvd_right .. 
  obtain ⟨j,hj⟩ : g ∣ x := Nat.gcd_dvd_left ..
  obtain ⟨u,hu⟩ := gd.trans (Nat.gcd_dvd_left y z)
  obtain ⟨v,hv⟩ := gd.trans (Nat.gcd_dvd_right y z)
  have S : Sol p (g*j) (g*u) (g*v) := hj ▸ hu ▸ hv ▸ sol
  obtain ⟨q,d,qp,_,dp,dv,shift,alt⟩ := RawIndex.necessary p j g u v hp p2 S
  change 14*g≤x
  rw [hj]
  by_contra! h
  have jl : j<14 := by
    by_contra! ge
    have := Nat.mul_le_mul_left g ge
    nlinarith only [h,this]
  have jp : 0<j := by by_contra! h; simpa [show j=0 by omega] using S.1
  have dl := Nat.le_of_dvd (pow_pos jp 2) dv
  have test := cert ⟨j,jl⟩ jp d (List.mem_range.mpr (by dsimp; omega)) dp dv
  change validates p j d (table j d) = true ∧
    (d<j → ∀ q : Fin 27, q.val ∣ j+d → ¬ 4*j ∣ p+q.val) at test
  obtain ⟨ok,small⟩ := test
  rcases alt with hd | ⟨dj,div⟩
  · simp only [validates,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
    obtain ⟨⟨prod,pr⟩,outside⟩ := ok
    obtain ⟨b,hb⟩ := hd
    let m := 4*j
    have member := (residues_spec m _ (fun r hr => support r (List.contains_iff_mem.mp (pr r hr)))
      (q%m) (b%m)).mpr ⟨q,b,hb.symm.trans prod.symm,rfl,rfl⟩
    have fail := outside _ member
    have eq := Nat.mod_eq_zero_of_dvd shift
    have eq' : (p+q%m)%m=0 := by simpa only [Nat.add_mod_mod] using (show (p+q)%m=0 from eq)
    change ((p+q%m)%m != 0) = true at fail
    simp [eq'] at fail
  · have := Nat.le_of_dvd (by omega : 0<j+d) div
    exact small dj ⟨q,by omega⟩ div shift

private def fsA : Factors
  | 1, 1 => [2, 9245101]
  | 2, 1 => [3, 19, 648779]
  | 2, 2 => [2, 2, 9245101]
  | 2, 4 => [2, 3, 3, 17, 120851]
  | 3, 1 => [2, 2, 7, 1981093]
  | 3, 3 => [2, 3, 9245101]
  | 3, 9 => [2, 2, 3, 157, 29443]
  | 4, 1 => [5, 14792161]
  | 4, 2 => [2, 3, 19, 648779]
  | 4, 4 => [2, 2, 2, 9245101]
  | 4, 8 => [2, 2, 3, 3, 17, 120851]
  | 4, 16 => [2, 2, 5, 137, 26993]
  | 5, 1 => [2, 3, 3, 283, 18149]
  | 5, 5 => [2, 5, 9245101]
  | 5, 25 => [2, 3, 5, 7, 23, 19141]
  | 6, 1 => [13, 37, 230647]
  | 6, 2 => [2, 2, 2, 7, 1981093]
  | 6, 3 => [3, 3, 19, 648779]
  | 6, 4 => [2, 5, 151, 73471]
  | 6, 6 => [2, 2, 3, 9245101]
  | 6, 9 => [3, 5, 7, 11, 96053]
  | 6, 12 => [2, 3, 3, 3, 17, 120851]
  | 6, 18 => [2, 2, 2, 3, 157, 29443]
  | 6, 36 => [2, 3, 18490207]
  | 7, 1 => [2, 2, 2, 2, 29, 278947]
  | 7, 7 => [2, 7, 9245101]
  | 7, 49 => [2, 2, 2, 2, 2, 7, 11, 52529]
  | 8, 1 => [3, 11, 313, 14321]
  | 8, 2 => [2, 5, 14792161]
  | 8, 4 => [2, 2, 3, 19, 648779]
  | 8, 8 => [2, 2, 2, 2, 9245101]
  | 8, 16 => [2, 2, 2, 3, 3, 17, 120851]
  | 8, 32 => [2, 2, 2, 5, 137, 26993]
  | 8, 64 => [2, 2, 2, 3, 1381, 4463]
  | 9, 1 => [2, 5, 17, 197, 4969]
  | 9, 3 => [2, 2, 3, 7, 1981093]
  | 9, 9 => [2, 3, 3, 9245101]
  | 9, 27 => [2, 2, 3, 3, 157, 29443]
  | 9, 81 => [2, 3, 3, 5, 1849021]
  | 10, 1 => [7, 31, 223, 3821]
  | 10, 2 => [2, 2, 3, 3, 283, 18149]
  | 10, 4 => [2, 11, 23, 365419]
  | 10, 5 => [3, 5, 19, 648779]
  | 10, 10 => [2, 2, 5, 9245101]
  | 10, 20 => [2, 3, 3, 5, 17, 120851]
  | 10, 25 => [5, 857, 43151]
  | 10, 50 => [2, 2, 3, 5, 7, 23, 19141]
  | 10, 100 => [2, 5, 19, 973169]
  | 11, 1 => [2, 2, 3, 439, 38609]
  | 11, 11 => [2, 11, 9245101]
  | 11, 121 => [2, 2, 3, 3, 11, 13, 39509]
  | 12, 1 => [199, 1114987]
  | 12, 2 => [2, 13, 37, 230647]
  | 12, 3 => [3, 5, 14792161]
  | 12, 4 => [2, 2, 2, 2, 7, 1981093]
  | 12, 6 => [2, 3, 3, 19, 648779]
  | 12, 8 => [2, 2, 5, 151, 73471]
  | 12, 9 => [3, 59, 59, 21247]
  | 12, 12 => [2, 2, 2, 3, 9245101]
  | 12, 16 => [2, 2, 55470607]
  | 12, 18 => [2, 3, 5, 7, 11, 96053]
  | 12, 24 => [2, 2, 3, 3, 3, 17, 120851]
  | 12, 36 => [2, 2, 2, 2, 3, 157, 29443]
  | 12, 48 => [2, 2, 3, 5, 137, 26993]
  | 12, 72 => [2, 2, 3, 18490207]
  | 12, 144 => [2, 2, 3, 7, 2641459]
  | 13, 1 => [2, 257, 467651]
  | 13, 13 => [2, 13, 9245101]
  | 13, 169 => [2, 13, 9245107]
  | _, _ => []

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem testsA : certified 18490201 fsA := by
  unfold certified
  decide +kernel

theorem leastA : Nat.Prime 18490201 ∧ jacobiSym 13 18490201 = -1 ∧
    ∀ a : ℕ, 0<a → a<13 → jacobiSym a 18490201=1 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro a ha h
  interval_cases a <;> norm_num

theorem witnessA : Sol 18490201 4631032 2523912440 3333403451571460 ∧
    4631032 = 14 * Nat.gcd 4631032 (Nat.gcd 2523912440 3333403451571460) := by
  refine ⟨⟨by decide,by decide,by decide,by norm_num⟩,by decide⟩

theorem lowerA (x y z : ℕ) (h : Sol 18490201 x y z) : 14*Nat.gcd x (Nat.gcd y z)≤x :=
  lower _ _ _ _ leastA.1 (by decide) h _ testsA

private def fsB : Factors
  | 1, 1 => [2, 95866021]
  | 2, 1 => [3, 127821361]
  | 2, 2 => [2, 2, 95866021]
  | 2, 4 => [2, 3, 97, 658873]
  | 3, 1 => [2, 2, 11251, 12781]
  | 3, 3 => [2, 3, 95866021]
  | 3, 9 => [2, 2, 3, 7, 6847573]
  | 4, 1 => [5, 41, 3741113]
  | 4, 2 => [2, 3, 127821361]
  | 4, 4 => [2, 2, 2, 95866021]
  | 4, 8 => [2, 2, 3, 97, 658873]
  | 4, 16 => [2, 2, 5, 38346409]
  | 5, 1 => [2, 3, 7, 7, 3260749]
  | 5, 5 => [2, 5, 95866021]
  | 5, 25 => [2, 3, 5, 11, 2905031]
  | 6, 1 => [15331, 75037]
  | 6, 2 => [2, 2, 2, 11251, 12781]
  | 6, 3 => [3, 3, 127821361]
  | 6, 4 => [2, 5, 5, 5, 7, 677, 971]
  | 6, 6 => [2, 2, 3, 95866021]
  | 6, 9 => [3, 5, 409, 187513]
  | 6, 12 => [2, 3, 3, 97, 658873]
  | 6, 18 => [2, 2, 2, 3, 7, 6847573]
  | 6, 36 => [2, 3, 13, 14748619]
  | 7, 1 => [2, 2, 2, 2, 2, 2, 2, 2, 5242673]
  | 7, 7 => [2, 7, 95866021]
  | 7, 49 => [2, 2, 2, 2, 7, 23, 137, 3803]
  | 8, 1 => [3, 3, 170428481]
  | 8, 2 => [2, 5, 41, 3741113]
  | 8, 4 => [2, 2, 3, 127821361]
  | 8, 8 => [2, 2, 2, 2, 95866021]
  | 8, 16 => [2, 2, 2, 3, 97, 658873]
  | 8, 32 => [2, 2, 2, 5, 38346409]
  | 8, 64 => [2, 2, 2, 3, 3, 3, 7101187]
  | 9, 1 => [2, 5, 11, 127, 149, 829]
  | 9, 3 => [2, 2, 3, 11251, 12781]
  | 9, 9 => [2, 3, 3, 95866021]
  | 9, 27 => [2, 2, 3, 3, 7, 6847573]
  | 9, 81 => [2, 3, 3, 5, 5, 29, 132229]
  | 10, 1 => [23, 83361757]
  | 10, 2 => [2, 2, 3, 7, 7, 3260749]
  | 10, 4 => [2, 89, 10771463]
  | 10, 5 => [3, 5, 127821361]
  | 10, 10 => [2, 2, 5, 95866021]
  | 10, 20 => [2, 3, 5, 97, 658873]
  | 10, 25 => [5, 17, 941, 23971]
  | 10, 50 => [2, 2, 3, 5, 11, 2905031]
  | 10, 100 => [2, 5, 7, 7, 3912899]
  | 11, 1 => [2, 2, 3, 13, 571, 23677]
  | 11, 11 => [2, 11, 95866021]
  | 11, 121 => [2, 2, 3, 11, 17, 79, 11897]
  | 12, 1 => [7, 659, 498761]
  | 12, 2 => [2, 15331, 75037]
  | 12, 3 => [3, 5, 41, 3741113]
  | 12, 4 => [2, 2, 2, 2, 11251, 12781]
  | 12, 6 => [2, 3, 3, 127821361]
  | 12, 8 => [2, 2, 5, 5, 5, 7, 677, 971]
  | 12, 9 => [3, 766928167]
  | 12, 12 => [2, 2, 2, 3, 95866021]
  | 12, 16 => [2, 2, 11, 11, 73, 65119]
  | 12, 18 => [2, 3, 5, 409, 187513]
  | 12, 24 => [2, 2, 3, 3, 97, 658873]
  | 12, 36 => [2, 2, 2, 2, 3, 7, 6847573]
  | 12, 48 => [2, 2, 3, 5, 38346409]
  | 12, 72 => [2, 2, 3, 13, 14748619]
  | 12, 144 => [2, 2, 3, 191732053]
  | 13, 1 => [2, 29, 42974423]
  | 13, 13 => [2, 13, 95866021]
  | 13, 169 => [2, 13, 95866027]
  | _, _ => []

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
private theorem testsB : certified 191732041 fsB := by
  unfold certified
  decide +kernel

theorem leastB : Nat.Prime 191732041 ∧ jacobiSym 11 191732041 = -1 ∧
    ∀ a : ℕ, 0<a → a<11 → jacobiSym a 191732041=1 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro a ha h
  interval_cases a <;> norm_num

theorem witnessB : Sol 191732041 47947340 160383852300 2196480238922967450 ∧
    47947340 = 14 * Nat.gcd 47947340 (Nat.gcd 160383852300 2196480238922967450) := by
  refine ⟨⟨by decide,by decide,by decide,by norm_num⟩,by decide⟩

theorem lowerB (x y z : ℕ) (h : Sol 191732041 x y z) : 14*Nat.gcd x (Nat.gcd y z)≤x :=
  lower _ _ _ _ leastB.1 (by decide) h _ testsB

#print axioms lowerA
#print axioms leastA
#print axioms witnessA
#print axioms lowerB
#print axioms leastB
#print axioms witnessB
end ErdosStrausOrdered.IndexCounterexamples
