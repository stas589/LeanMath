import TwoTargets

namespace ErdosStrausOrdered.DivisorTable

structure Spectrum (s : ℕ) where
  x : ZMod s
  ds : Finset (ZMod s)
deriving DecidableEq

variable {s : ℕ}

def step (a : ZMod s) (v : Spectrum s) : Spectrum s :=
  ⟨a*v.x,v.ds ∪ v.ds.image (a*·) ∪ v.ds.image (a^2*·)⟩

def exactSpec (n : ℕ) (v : Spectrum s) : Prop :=
  v.x=n ∧ ∀ u, u ∈ v.ds ↔ ∃ d : ℕ, d ∣ n^2 ∧ (d:ZMod s)=u

def wins (target : ZMod s) (v : Spectrum s) : Prop := -v.x ∈ v.ds ∨ target ∈ v.ds
instance (target : ZMod s) (v : Spectrum s) : Decidable (wins target v) := by unfold wins; infer_instance

theorem update_spec (q n : ℕ) (hq : q.Prime) (v : Spectrum s)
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
    have mem := (D (b:ZMod s)).2 ⟨b,hb,rfl⟩
    interval_cases i
    · simpa using Or.inl (Or.inl mem)
    · exact Or.inl (Or.inr ⟨_,mem,by simp⟩)
    · exact Or.inr ⟨_,mem,by simp⟩

theorem keep_win {target : ZMod s} (q : ZMod s) (v : Spectrum s) (h : wins target v) : wins target (step q v) := by
  rcases h with h|h
  · left
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_,h,by simp [step]⟩))
  · right
    exact Finset.mem_union_left _ (Finset.mem_union_left _ h)

/-- A finite certificate tracks exact divisor residues until a target is hit.
The accepting state is absorbing because multiplying the first denominator
preserves each of the two targets. -/
theorem tracks {F : Type} [DecidableEq F] (base : ℕ) (target : ZMod s)
    (init done : F) (repr : F → Spectrum s) (valid : F → Bool)
    (next : ZMod s → F → F) (initial : exactSpec base (repr init))
    (ok : valid init=true) (distinct : init≠done)
    (absorbs : ∀ q, next q done=done) (finished : valid done=true)
    (table : ∀ f q, valid f=true → q≠0 → f≠done →
      valid (next q f)=true ∧ ¬ wins target (repr f) ∧
      (if next q f=done then wins target (step q (repr f)) else step q (repr f)=repr (next q f)))
    (fs : List ℕ) (pr : ∀ q ∈ fs, q.Prime) (nz : ∀ q ∈ fs, (q:ZMod s)≠0) :
    ∃ v, exactSpec (base*fs.prod) v ∧ valid ((fs.map Nat.cast).foldr next init)=true ∧
      (if (fs.map Nat.cast).foldr next init=done then wins target v else v=repr ((fs.map Nat.cast).foldr next init)) := by
  induction fs with
  | nil => exact ⟨repr init,by simpa using initial,ok,by simp [distinct]⟩
  | cons q qs ih =>
    obtain ⟨v,hv,ok,desc⟩ := ih (fun a h => pr a (by simp [h])) (fun a h => nz a (by simp [h]))
    refine ⟨step q v,by simpa [mul_left_comm] using update_spec q _ (pr q (by simp)) v hv,?_⟩
    let f := (qs.map (Nat.cast : ℕ → ZMod s)).foldr next init
    change valid f=true at ok
    change (if f=done then wins target v else v=repr f) at desc
    change valid (next q f)=true ∧ (if next q f=done then wins target (step q v) else _)
    by_cases win : f=done
    · rw [ite_eq_left win] at desc
      simp [win,absorbs,finished,keep_win _ _ desc]
    · rw [ite_eq_right win] at desc
      rw [desc]
      have h := table f q ok (nz q (by simp)) win
      exact ⟨h.1,h.2.2⟩

end ErdosStrausOrdered.DivisorTable
