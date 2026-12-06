import TwoTargets
import Mathlib.Tactic.NormNum.Prime

namespace ErdosStrausOrdered.Eleven

abbrev R := ZMod 11

private structure Spectrum where
  x : R
  ds : Finset R
deriving DecidableEq

private def step (a : R) (v : Spectrum) : Spectrum :=
  ⟨a*v.x,v.ds ∪ v.ds.image (a*·) ∪ v.ds.image (a^2*·)⟩

private def exactSpec (n : ℕ) (v : Spectrum) : Prop :=
  v.x=n ∧ ∀ u, u ∈ v.ds ↔ ∃ d : ℕ, d ∣ n^2 ∧ (d:R)=u

private def wins (v : Spectrum) : Prop := -v.x ∈ v.ds ∨ 8 ∈ v.ds
private instance (v : Spectrum) : Decidable (wins v) := by unfold wins; infer_instance

private theorem update_spec (q n : ℕ) (hq : q.Prime) (v : Spectrum)
    (spec : exactSpec n v) : exactSpec (q*n) (step q v) := by
  obtain ⟨X,D⟩ := spec
  refine ⟨by simp [step,X],?_⟩
  intro u
  simp only [step,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ((a|⟨b,hb,rfl⟩)|⟨b,hb,rfl⟩)
    · obtain ⟨d,h,e⟩ := (D _).1 a
      exact ⟨d,(mul_pow q n 2 ▸ h.trans (dvd_mul_left ..)),e⟩
    · obtain ⟨d,h,rfl⟩ := (D _).1 hb
      exact ⟨q*d,mul_pow q n 2 ▸ Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0)) h,by simp⟩
    · obtain ⟨d,h,rfl⟩ := (D _).1 hb
      exact ⟨q^2*d,mul_pow q n 2 ▸ Nat.mul_dvd_mul dvd_rfl h,by simp⟩
  · rintro ⟨d,hd,rfl⟩
    rw [mul_pow] at hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hq).1 ha
    have mem := (D (b:R)).2 ⟨b,hb,rfl⟩
    interval_cases i
    · simpa using Or.inl (Or.inl mem)
    · exact Or.inl (Or.inr ⟨_,mem,by simp⟩)
    · exact Or.inr ⟨_,mem,by simp⟩

private theorem keep_win (q : R) (v : Spectrum) (h : wins v) : wins (step q v) := by
  rcases h with h|h
  · left
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_,h,by simp [step]⟩))
  · right
    exact Finset.mem_union_left _ (Finset.mem_union_left _ h)

def squareResidue (q : R) : Bool := [1,3,4,5,9].contains q

private inductive Phase where
  | start | squares (x : R) | two | six | both | won
deriving DecidableEq, Fintype

private def repr : Phase → Spectrum
  | .start => ⟨3,{1,3,9}⟩
  | .squares x => ⟨x,{1,3,4,5,9}⟩
  | .two => ⟨6,{1,2,3,4,6,7,9}⟩
  | .six => ⟨7,{1,3,5,6,7,9,10}⟩
  | .both => ⟨3,{1,2,3,4,5,6,7,9,10}⟩
  | .won => ⟨0,∅⟩

private def valid : Phase → Bool
  | .squares x => squareResidue x
  | _ => true

private def next (q : R) (f : Phase) : Phase :=
  if q=1 then f else match f with
  | .start => if squareResidue q then .squares (3*q) else
      if q=2 then .two else if q=6 then .six else .won
  | .squares x => if squareResidue q then .squares (q*x) else .won
  | .two => if q=6 then .both else .won
  | .six => if q=2 then .both else .won
  | .both | .won => .won

private def same (a b : Spectrum) := a.x=b.x ∧ ∀ t : R, t ∈ a.ds ↔ t ∈ b.ds
private instance (a b : Spectrum) : Decidable (same a b) := by unfold same; infer_instance

private theorem eq_of_same (a b : Spectrum) (h : same a b) : a=b := by
  obtain ⟨x,d⟩ := a
  obtain ⟨y,e⟩ := b
  obtain ⟨h,k⟩ := h
  congr
  exact Finset.ext k

private def checkTable (f : Phase) (q : R) : Bool := decide (
    valid f=true → q≠0 → f≠.won →
    valid (next q f)=true ∧ ¬ wins (repr f) ∧
    (next q f=.won → wins (step q (repr f))) ∧ (next q f≠.won → same (step q (repr f)) (repr (next q f))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ (f : Phase) (q : R), checkTable f q=true := by
  intro f q
  cases f with
  | squares a => fin_cases a <;> fin_cases q <;> decide +kernel
  | _ => fin_cases q <;> decide +kernel

private theorem table : ∀ (f : Phase) (q : R), valid f=true → q≠0 → f≠.won →
    valid (next q f)=true ∧ ¬ wins (repr f) ∧
    (if next q f=.won then wins (step q (repr f)) else step q (repr f)=repr (next q f)) := by
  intro f q h₁ h₂ h₃
  have good := of_decide_eq_true (checked f q)
  obtain ⟨a,b,c,d⟩ := good h₁ h₂ h₃
  exact ⟨a,b,by split <;> rename_i h; exact c h; exact eq_of_same _ _ (d h)⟩

private def run : List R → Phase
  | [] => .start
  | a::xs => next a (run xs)

private theorem follows (fs : List ℕ) (pr : ∀ q ∈ fs, q.Prime)
    (nz : ∀ q ∈ fs, (q:R)≠0) :
    ∃ v, exactSpec (3*fs.prod) v ∧ valid (run (fs.map Nat.cast))=true ∧
      (if run (fs.map Nat.cast)=.won then wins v else v=repr (run (fs.map Nat.cast))) := by
  induction fs with
  | nil =>
    refine ⟨repr .start,⟨by decide,?_⟩,rfl,rfl⟩
    intro u
    constructor
    · intro h
      simp [repr] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨3,by decide,rfl⟩
      · exact ⟨9,by decide,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      have hh : d ∣ 3^2 := by simpa using hd
      obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).1 hh
      interval_cases i <;> decide
  | cons q qs ih =>
    obtain ⟨v,hv,ok,desc⟩ := ih (fun a h => pr a (by simp [h])) (fun a h => nz a (by simp [h]))
    refine ⟨step q v,by simpa [mul_left_comm] using update_spec q _ (pr q (by simp)) v hv,?_⟩
    let f := run (qs.map (Nat.cast : ℕ → R))
    change valid f=true at ok
    change (if f=.won then wins v else v=repr f) at desc
    change valid (next q f)=true ∧ (if next q f=.won then wins (step q v) else _)
    by_cases win : f=.won
    · rw [ite_eq_left win] at desc
      have n : next q f=.won := by simp [next,win]
      simp [n,valid,keep_win _ _ desc]
    · rw [ite_eq_right win] at desc
      rw [desc]
      have h := table f q ok (nz q (by simp)) win
      exact ⟨h.1,h.2.2⟩

private def sqPhase : Phase → Bool
  | .start | .squares _ => true
  | _ => false

private def okTrans (a : R) (f : Phase) : Bool := decide (
    (sqPhase (next a f)=true ↔ squareResidue a=true ∧ sqPhase f=true) ∧
    (next a f=.start ↔ a=1 ∧ f=.start) ∧
    (next a f=.two ↔ (a=1 ∧ f=.two) ∨ (a=2 ∧ f=.start)) ∧
    (next a f=.six ↔ (a=1 ∧ f=.six) ∨ (a=6 ∧ f=.start)) ∧
    (next a f=.both ↔ (a=1 ∧ f=.both) ∨ (a=2 ∧ f=.six) ∨ (a=6 ∧ f=.two)))
private theorem ok_trans (a : R) (f : Phase) : okTrans a f=true := by
  cases f with
  | squares x => fin_cases x <;> fin_cases a <;> decide
  | _ => fin_cases a <;> decide

private theorem transitions (a : R) (f : Phase) :
    (sqPhase (next a f)=true ↔ squareResidue a=true ∧ sqPhase f=true) ∧
    (next a f=.start ↔ a=1 ∧ f=.start) ∧
    (next a f=.two ↔ (a=1 ∧ f=.two) ∨ (a=2 ∧ f=.start)) ∧
    (next a f=.six ↔ (a=1 ∧ f=.six) ∨ (a=6 ∧ f=.start)) ∧
    (next a f=.both ↔ (a=1 ∧ f=.both) ∨ (a=2 ∧ f=.six) ∨ (a=6 ∧ f=.two)) := of_decide_eq_true (ok_trans a f)

private def nonones (qs : List R) := qs.filter (· != 1)

private theorem classify (qs : List R) :
    (sqPhase (run qs)=true ↔ ∀ a ∈ qs, squareResidue a=true) ∧
    (run qs=.start ↔ nonones qs=[]) ∧
    (run qs=.two ↔ nonones qs=[2]) ∧ (run qs=.six ↔ nonones qs=[6]) ∧
    (run qs=.both ↔ nonones qs=[2,6] ∨ nonones qs=[6,2]) := by
  induction qs with
  | nil => decide
  | cons a xs ih =>
    obtain ⟨i,j,k,l,m⟩ := ih
    obtain ⟨u,v,w,t,b⟩ := transitions a (run xs)
    simp only [run,u,v,w,t,b,i,j,k,l,m,List.forall_mem_cons]
    by_cases h : a=1
    · subst a
      simp [nonones,show (1:R)≠2 by decide,show (1:R)≠6 by decide]
    · simp [nonones,h]

/-- After deleting 1, the exceptional nonsquare profiles have at most
one 2 and one 6, in either order. -/
def exception (qs : List R) : Prop :=
  (∀ a ∈ qs, squareResidue a=true) ∨ nonones qs ∈ [[],[2],[6],[2,6],[6,2]]

private theorem run_classes (qs : List R) : run qs≠.won ↔ exception qs := by
  obtain ⟨i,j,k,l,m⟩ := classify qs
  simp only [exception,List.mem_cons,List.not_mem_nil,or_false]
  rw [←i,←j,←k,←l,←m]
  cases run qs <;> simp [sqPhase]

theorem offset_eleven (p m : ℕ) (hp : p.Prime) (big : 11<p)
    (off : 4*(3*m)=p+11) (fs : List ℕ) (fac : fs.prod=m)
    (pr : ∀ q ∈ fs, q.Prime) :
    (¬ ∃ y z, Sol p (3*m) y z) ↔ exception (fs.map Nat.cast) := by
  have nz (q : ℕ) (h : q ∈ fs) : (q:R)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff q 11).1 z
    have dm := d.trans (fac ▸ List.dvd_prod h)
    obtain ⟨k,hk⟩ := dm
    have pd : 11 ∣ p := by omega
    rcases (Nat.dvd_prime hp).1 pd with e|e <;> omega
  obtain ⟨v,spec,valid,desc⟩ := follows fs pr nz
  rw [fac] at spec
  rw [←run_classes]
  let f := run (fs.map (Nat.cast : ℕ → R))
  change (¬ ∃ y z, Sol p (3*m) y z) ↔ f≠.won
  have win : (∃ y z, Sol p (3*m) y z) ↔ wins v := by
    rw [two_targets p (3*m) 11 hp (by decide) big off]
    have eq1 (d : ℕ) : 11 ∣ 3*m+d ↔ (d:R)= -v.x := by
      rw [←ZMod.natCast_eq_zero_iff,spec.1,Nat.cast_add]
      exact add_eq_zero_iff_neg_eq.trans eq_comm
    have eq2 (d : ℕ) : 11 ∣ 1+4*d ↔ (d:R)=8 := by
      rw [←ZMod.natCast_eq_zero_iff]
      push_cast
      exact (by decide : ∀ a : R, 1+4*a=0 ↔ a=8) d
    unfold wins
    rw [spec.2,spec.2]
    simp_rw [eq1,eq2]
    grind
  rw [win]
  change (if f=.won then wins v else v=repr f) at desc
  by_cases h : f=.won
  · simpa [h] using (show wins v from by simpa [h] using desc)
  · rw [ite_eq_right h] at desc
    simp [h,desc,(table f 1 valid (by decide) h).2.1]

#print axioms offset_eleven
end ErdosStrausOrdered.Eleven
