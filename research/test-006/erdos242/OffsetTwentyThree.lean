import DivisorTable

namespace ErdosStrausOrdered.TwentyThree
open DivisorTable

abbrev R := ZMod 23

def squareResidue (q : R) : Bool := [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18].contains q

private inductive Phase where
  | start | squares (x : R) | five | fourteen | both | won
deriving DecidableEq, Fintype

private def repr : Phase → Spectrum 23
  | .start => ⟨6,{1,2,3,4,6,9,12,13,18}⟩
  | .squares x => ⟨x,{1,2,3,4,6,8,9,12,13,16,18}⟩
  | .five => ⟨7,{1,2,3,4,5,6,7,8,9,10,12,13,14,15,18,19,20,21,22}⟩
  | .fourteen => ⟨15,{1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18,19,21,22}⟩
  | .both => ⟨6,{1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22}⟩
  | .won => ⟨0,∅⟩

private def valid : Phase → Bool
  | .squares x => squareResidue x
  | _ => true

private def next (q : R) (f : Phase) : Phase :=
  if q=1 then f else match f with
  | .start => if squareResidue q then .squares (6*q) else
      if q=5 then .five else if q=14 then .fourteen else .won
  | .squares x => if squareResidue q then .squares (q*x) else .won
  | .five => if q=14 then .both else .won
  | .fourteen => if q=5 then .both else .won
  | .both | .won => .won

private def same (a b : Spectrum 23) := a.x=b.x ∧ ∀ t : R, t ∈ a.ds ↔ t ∈ b.ds
private instance (a b : Spectrum 23) : Decidable (same a b) := by unfold same; infer_instance

private theorem eq_of_same (a b : Spectrum 23) (h : same a b) : a=b := by
  obtain ⟨x,d⟩ := a
  obtain ⟨y,e⟩ := b
  obtain ⟨h,k⟩ := h
  congr
  exact Finset.ext k

private def checkTable (f : Phase) (q : R) : Bool := decide (
    valid f=true → q≠0 → f≠.won →
    valid (next q f)=true ∧ ¬ wins 17 (repr f) ∧
    (next q f=.won → wins 17 (step q (repr f))) ∧ (next q f≠.won → same (step q (repr f)) (repr (next q f))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ (f : Phase) (q : R), checkTable f q=true := by
  intro f q
  cases f with
  | squares a => fin_cases a <;> fin_cases q <;> decide +kernel
  | _ => fin_cases q <;> decide +kernel

private theorem table : ∀ (f : Phase) (q : R), valid f=true → q≠0 → f≠.won →
    valid (next q f)=true ∧ ¬ wins 17 (repr f) ∧
    (if next q f=.won then wins 17 (step q (repr f)) else step q (repr f)=repr (next q f)) := by
  intro f q h₁ h₂ h₃
  have good := of_decide_eq_true (checked f q)
  obtain ⟨a,b,c,d⟩ := good h₁ h₂ h₃
  exact ⟨a,b,by split <;> rename_i h; exact c h; exact eq_of_same _ _ (d h)⟩

private def run (qs : List R) : Phase := qs.foldr next .start

private theorem initial : exactSpec 6 (repr .start) := by
  let v : Spectrum 23 := ⟨1,{1}⟩
  have one : exactSpec 1 v := ⟨rfl,by intro u; simp [v,eq_comm]⟩
  have h := update_spec 3 (2*1) (by decide) _ (update_spec 2 1 (by decide) v one)
  have e : step 3 (step 2 v)=repr .start := eq_of_same _ _ (by dsimp only [v]; decide)
  exact e ▸ h

private theorem follows (fs : List ℕ) (pr : ∀ q ∈ fs, q.Prime)
    (nz : ∀ q ∈ fs, (q:R)≠0) :
    ∃ v, exactSpec (6*fs.prod) v ∧ valid (run (fs.map Nat.cast))=true ∧
      (if run (fs.map Nat.cast)=.won then wins 17 v else v=repr (run (fs.map Nat.cast))) := by
  exact tracks 6 17 .start .won repr valid next initial rfl (by decide)
    (fun q => by simp [next]) rfl table fs pr nz

private def sqPhase : Phase → Bool
  | .start | .squares _ => true
  | _ => false

private def okTrans (a : R) (f : Phase) : Bool := decide (
    (sqPhase (next a f)=true ↔ squareResidue a=true ∧ sqPhase f=true) ∧
    (next a f=.start ↔ a=1 ∧ f=.start) ∧
    (next a f=.five ↔ (a=1 ∧ f=.five) ∨ (a=5 ∧ f=.start)) ∧
    (next a f=.fourteen ↔ (a=1 ∧ f=.fourteen) ∨ (a=14 ∧ f=.start)) ∧
    (next a f=.both ↔ (a=1 ∧ f=.both) ∨ (a=5 ∧ f=.fourteen) ∨ (a=14 ∧ f=.five)))
private theorem ok_trans (a : R) (f : Phase) : okTrans a f=true := by
  cases f with
  | squares x => fin_cases x <;> fin_cases a <;> decide
  | _ => fin_cases a <;> decide

private theorem transitions (a : R) (f : Phase) :
    (sqPhase (next a f)=true ↔ squareResidue a=true ∧ sqPhase f=true) ∧
    (next a f=.start ↔ a=1 ∧ f=.start) ∧
    (next a f=.five ↔ (a=1 ∧ f=.five) ∨ (a=5 ∧ f=.start)) ∧
    (next a f=.fourteen ↔ (a=1 ∧ f=.fourteen) ∨ (a=14 ∧ f=.start)) ∧
    (next a f=.both ↔ (a=1 ∧ f=.both) ∨ (a=5 ∧ f=.fourteen) ∨ (a=14 ∧ f=.five)) := of_decide_eq_true (ok_trans a f)

private def nonones (qs : List R) := qs.filter (· != 1)

private theorem classify (qs : List R) :
    (sqPhase (run qs)=true ↔ ∀ a ∈ qs, squareResidue a=true) ∧
    (run qs=.start ↔ nonones qs=[]) ∧
    (run qs=.five ↔ nonones qs=[5]) ∧ (run qs=.fourteen ↔ nonones qs=[14]) ∧
    (run qs=.both ↔ nonones qs=[5,14] ∨ nonones qs=[14,5]) := by
  induction qs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨i,j,k,l,m⟩ := ih
    obtain ⟨u,v,w,t,b⟩ := transitions a (run xs)
    simp only [show run (a::xs)=next a (run xs) by rfl,u,v,w,t,b,i,j,k,l,m,List.forall_mem_cons]
    by_cases h : a=1
    · subst a
      simp [nonones,show (1:R)≠5 by decide,show (1:R)≠14 by decide]
    · simp [nonones,h]

/-- After deleting 1, the exceptional nonsquare profiles have at most
one 5 and one 14, in either order. -/
def exception (qs : List R) : Prop :=
  (∀ a ∈ qs, squareResidue a=true) ∨ nonones qs ∈ [[],[5],[14],[5,14],[14,5]]

private theorem run_classes (qs : List R) : run qs≠.won ↔ exception qs := by
  obtain ⟨i,j,k,l,m⟩ := classify qs
  simp only [exception,List.mem_cons,List.not_mem_nil,or_false]
  rw [←i,←j,←k,←l,←m]
  cases run qs <;> simp [sqPhase]

theorem offset_twenty_three (p m : ℕ) (hp : p.Prime) (big : 23<p)
    (off : 4*(6*m)=p+23) (fs : List ℕ) (fac : fs.prod=m)
    (pr : ∀ q ∈ fs, q.Prime) :
    (¬ ∃ y z, Sol p (6*m) y z) ↔ exception (fs.map Nat.cast) := by
  have nz (q : ℕ) (h : q ∈ fs) : (q:R)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff q 23).1 z
    have dm := d.trans (fac ▸ List.dvd_prod h)
    obtain ⟨k,hk⟩ := dm
    have pd : 23 ∣ p := by omega
    rcases (Nat.dvd_prime hp).1 pd with e|e <;> omega
  obtain ⟨v,spec,valid,desc⟩ := follows fs pr nz
  rw [fac] at spec
  rw [←run_classes]
  let f := run (fs.map (Nat.cast : ℕ → R))
  change (¬ ∃ y z, Sol p (6*m) y z) ↔ f≠.won
  have win : (∃ y z, Sol p (6*m) y z) ↔ wins 17 v := by
    rw [two_targets p (6*m) 23 hp (by decide) big off]
    have eq1 (d : ℕ) : 23 ∣ 6*m+d ↔ (d:R)= -v.x := by
      rw [←ZMod.natCast_eq_zero_iff,spec.1,Nat.cast_add]
      exact add_eq_zero_iff_neg_eq.trans eq_comm
    have eq2 (d : ℕ) : 23 ∣ 1+4*d ↔ (d:R)=17 := by
      rw [←ZMod.natCast_eq_zero_iff]
      push_cast
      exact (by decide : ∀ a : R, 1+4*a=0 ↔ a=17) d
    unfold wins
    rw [spec.2,spec.2]
    simp_rw [eq1,eq2]
    grind
  rw [win]
  change (if f=.won then wins 17 v else v=repr f) at desc
  by_cases h : f=.won
  · simpa [h] using (show wins 17 v from by simpa [h] using desc)
  · rw [ite_eq_right h] at desc
    simp [h,desc,(table f 1 valid (by decide) h).2.1]

/-- Factor the integer (p+23)/24 to test the shift for any hard prime. -/
theorem hard_prime (p : ℕ) (hp : p.Prime) (pr : p%24=1) (big : 23<p) :
    (¬ ∃ y z, Sol p ((p+23)/4) y z) ↔
      exception (((p+23)/24).primeFactorsList.map Nat.cast) := by
  let m := (p+23)/24
  have eq : 4*(6*m)=p+23 := by dsimp [m]; omega
  have fx : (p+23)/4=6*m := by omega
  rw [fx]
  exact offset_twenty_three p m hp big eq _ (Nat.prod_primeFactorsList (by omega))
    (fun _ h => Nat.prime_of_mem_primeFactorsList h)

theorem example_193 : Sol 193 52 676 65234 := by
  exact ⟨by decide,by decide,by decide,by norm_num⟩

#print axioms hard_prime
#print axioms example_193
end ErdosStrausOrdered.TwentyThree
