import HalfGap

namespace ErdosStrausOrdered.Ratios

private def Covered (p : ℕ) : Prop :=
  ∃ a b : ℕ, 0<a ∧ a<b ∧ a.Coprime b ∧ ¬p ∣ a*b ∧ HasRatio p a b

private theorem normalize (y z : ℕ) (yp : 0<y) (lt : y<z) :
    ∃ a b : ℕ, 0<a ∧ a<b ∧ a.Coprime b ∧ y=y.gcd z*a ∧ z=y.gcd z*b := by
  let g := y.gcd z
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ yp
  have yv : g*(y/g)=y := Nat.mul_div_cancel' (Nat.gcd_dvd_left y z)
  have zv : g*(z/g)=z := Nat.mul_div_cancel' (Nat.gcd_dvd_right y z)
  refine ⟨y/g,z/g,?_,(Nat.mul_lt_mul_left gp).mp (by rwa [yv,zv]),
    Nat.coprime_div_gcd_div_gcd gp,yv.symm,zv.symm⟩
  apply Nat.pos_of_ne_zero
  intro zero
  rw [zero,mul_zero] at yv
  omega

private theorem free_pair (p w y z : ℕ) (hp : p.Prime) (wp : 0<w) (yp : 0<y)
    (lt : y<z) (py : ¬p ∣ y) (pz : ¬p ∣ z)
    (frac : (4/p:ℚ)=1/w+1/y+1/z) : Covered p := by
  obtain ⟨a,b,ap,ab,cop,ya,zb⟩ := normalize y z yp lt
  have pa : ¬p ∣ a := fun h => py (ya ▸ h.trans (dvd_mul_left ..))
  have pb : ¬p ∣ b := fun h => pz (zb ▸ h.trans (dvd_mul_left ..))
  exact ⟨a,b,ap,ab,cop,fun h => (hp.dvd_mul.mp h).elim pa pb,
    w,y.gcd z,wp,Nat.gcd_pos_of_pos_left _ yp,by simpa only [←ya,←zb] using frac⟩

private theorem has_free_ratio (p x y z : ℕ) (hp : p.Prime) (po : 2<p)
    (sol : Sol p x y z) : Covered p := by
  have bound := first_below_half p x y z hp po sol
  obtain ⟨xp,xy,yz,frac⟩ := sol
  have px := Nat.not_dvd_of_pos_of_lt xp (by omega : x<p)
  have yp : 0<y := by omega
  by_cases py : p ∣ y
  · by_cases pz : p ∣ z
    · obtain ⟨a,b,ap,ab,cop,ya,zb⟩ := normalize y z yp yz
      let g := y.gcd z
      have gp : 0<g := Nat.gcd_pos_of_pos_left _ yp
      have bp : 0<b := by omega
      have PP := hp.pos
      have fr : (4/p:ℚ)=1/x+1/(g*a:ℕ)+1/(g*b:ℕ) := by simpa only [←ya,←zb,g] using frac
      obtain ⟨k,gk⟩ := Nat.dvd_gcd py pz
      change g=p*k at gk
      have eq : 4*x*(a*b)*g=p*(x*(a+b)+g*(a*b)) := by
        have h := fr
        push_cast at h
        field_simp at h
        norm_cast at h
        nlinarith only [h]
      have reduced : 4*x*(a*b)*k=x*(a+b)+p*k*(a*b) := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [gk] at eq
        nlinarith only [eq]
      have away : ¬p ∣ a*b := by
        intro dv
        have d : p ∣ x*(a+b)+p*k*(a*b) := reduced ▸ dv.trans ⟨4*x*k,by ring⟩
        have d' := Nat.dvd_sub d (show p ∣ p*k*(a*b) from ⟨k*(a*b),by ring⟩)
        rw [Nat.add_sub_cancel] at d'
        have sum := (hp.dvd_mul.mp d').resolve_left px
        have cr : (a*b).Coprime (a+b) :=
          (Nat.coprime_self_add_right.mpr cop).mul_left (Nat.coprime_add_self_right.mpr cop.symm)
        have bad := Nat.dvd_gcd dv sum
        rw [cr.gcd_eq_one] at bad
        exact hp.not_dvd_one bad
      exact ⟨a,b,ap,ab,cop,away,x,g,xp,gp,fr⟩
    · exact free_pair p y x z hp yp xp (by omega) px pz (by linarith)
  · exact free_pair p z x y hp (by omega) xp xy px py (by linarith)

private theorem distinct_pair (p w g : ℕ) (hp : p.Prime) (pr : p%4=1)
    (wp : 0<w) (gp : 0<g) : (4/p:ℚ)≠1/w+1/g+1/g := by
  intro eq
  have h : HasRatio p 1 1 := ⟨w,g,wp,gp,by simpa using eq⟩
  have away : ¬ p ∣ 1*1 := by simpa using hp.not_dvd_one
  obtain ⟨t,dt,H⟩ := (ratio_classes _ _ _ hp (Nat.odd_iff.mpr (by omega))
    (by decide) (by decide) (by decide) away).1 h
  have tl := Nat.le_of_dvd (by decide : 0<1+1) dt
  have tp := Nat.pos_of_dvd_of_pos dt (by decide)
  interval_cases t <;> rcases H with h|h <;> simp at h <;> omega

private theorem ordered_lower (p w g a b L : ℕ) (hp : p.Prime) (pr : p%4=1)
    (wp : 0<w) (gp : 0<g) (ap : 0<a) (ab : a<b)
    (fr : (4/p:ℚ)=1/w+1/(g*a:ℕ)+1/(g*b:ℕ)) (lw : L≤w) (la : L≤g*a) :
    ∃ x y z, L≤x ∧ Sol p x y z := by
  have low := Nat.mul_pos gp ap
  have lt := Nat.mul_lt_mul_of_pos_left ab gp
  have high := low.trans lt
  rcases lt_trichotomy w (g*a) with l|e|l
  · exact ⟨w,g*a,g*b,lw,wp,l,lt,fr⟩
  · exact False.elim (distinct_pair p (g*b) w hp pr high wp (by rw [e] at fr ⊢; linarith))
  · rcases lt_trichotomy w (g*b) with h|e|h
    · exact ⟨g*a,w,g*b,la,low,l,h,by linarith⟩
    · exact False.elim (distinct_pair p (g*a) w hp pr low wp (by rw [e] at fr ⊢; linarith))
    · exact ⟨g*a,g*b,w,la,low,lt,h,by linarith⟩

private theorem reorder (p a b : ℕ) (hp : p.Prime) (pr : p%4=1)
    (ap : 0<a) (ab : a<b) (h : HasRatio p a b) : ∃ x y z, Sol p x y z := by
  obtain ⟨w,g,wp,gp,fr⟩ := h
  obtain ⟨x,y,z,_,sol⟩ := ordered_lower p w g a b 0 hp pr wp gp ap ab fr (by omega) (by omega)
  exact ⟨x,y,z,sol⟩

/-- Global criterion over two coprime integers and a divisor of their sum. -/
theorem global_ratio_cover (p : ℕ) (hp : p.Prime) (pr : p%4=1) :
    (∃ x y z, Sol p x y z) ↔ ∃ a b t : ℕ, 0<a ∧ a<b ∧ a.Coprime b ∧
      ¬p ∣ a*b ∧ t ∣ a+b ∧ (4*(a*b) ∣ p+t ∨ 4*(a*b) ∣ 1+p*t) := by
  have pp := hp.two_le
  have odd := Nat.odd_iff.mpr (show p%2=1 by omega)
  constructor
  · rintro ⟨x,y,z,sol⟩
    obtain ⟨a,b,ap,ab,cop,away,h⟩ := has_free_ratio p x y z hp (by omega) sol
    obtain ⟨t,dt,H⟩ := (ratio_classes _ _ _ hp odd ap ab.le cop away).1 h
    exact ⟨a,b,t,ap,ab,cop,away,dt,H⟩
  · rintro ⟨a,b,t,ap,ab,cop,away,dt,H⟩
    exact reorder _ _ _ hp pr ap ab ((ratio_classes _ _ _ hp odd ap ab.le cop away).2 ⟨t,dt,H⟩)

private theorem second_class (p a b t k m : ℕ) (pr : p%8=1) (ap : 0<a)
    (_bp : 0<b) (tp : 0<t) (kp : 0<k) (sum : a+b=t*k) (prod : 1+p*t=4*(a*b)*m) :
    ∃ u : ℕ, u%4=3 ∧ t%4=3 ∧ (7≤u ∨ 7≤t) ∧
      b*u=p*a+k ∧ t*u=4*a^2*m+1 := by
  let u := 4*a*m*k-p
  have E : (4*a*m*k)*b=p*b+(p*a+k) := by
    calc
      _ = (4*(a*b)*m)*k := by ring
      _ = _ := by rw [←prod]; nlinarith only [congrArg (fun w : ℕ => p*w) sum]
  have lt : p<4*a*m*k := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    nlinarith only [E,this,kp,Nat.zero_le (p*a)]
  have eu : u+p=4*a*m*k := by dsimp [u]; omega
  have ur : u%4=3 := by
    have h : u+p=4*(a*m*k) := by rw [eu]; ring
    omega
  have tr : t%4=3 := by
    have h := congrArg (·%4) prod
    rw [show 4*(a*b)*m=4*(a*b*m) by ring] at h
    rw [Nat.mul_mod_right,Nat.add_mod,Nat.mul_mod,show p%4=1 by omega,one_mul,Nat.mod_mod] at h
    norm_num at h
    omega
  have R : b*u=p*a+k := by
    rw [←eu] at E
    nlinarith only [E]
  have S : t*u=4*a^2*m+1 := by
    apply Nat.add_right_cancel (m:=t*p)
    calc
      _ + t*p = t*(u+p) := by ring
      _ = 4*a*m*(t*k) := by rw [eu]; ring
      _ = (4*a^2*m+1) + t*p := by rw [←sum]; nlinarith only [prod]
  refine ⟨u,ur,tr,?_,R,S⟩
  by_contra! small
  have hU : u=3 := by omega
  have hT : t=3 := by omega
  rw [hU,hT] at S
  have factor : a^2*m=2 := by nlinarith only [S]
  have ampos : 0<m := by by_contra! h; simp [show m=0 by omega] at factor
  have a1 : a=1 := by
    have h := Nat.le_mul_of_pos_right (a^2) ampos
    nlinarith only [factor,h,ap,sq_nonneg ((a:ℤ)-2)]
  have m2 : m=2 := by simpa [a1] using factor
  rw [hU,a1,m2] at eu
  omega

/-- Sharp upper envelope of reduced ratios whose two members are coprime
to p, and exact characterization of the endpoint. -/
theorem ratio_envelope (p a b : ℕ) (hp : p.Prime) (pr : p%24=1)
    (ap : 0<a) (ab : a<b) (cop : a.Coprime b) (away : ¬p ∣ a*b) (has : HasRatio p a b) :
    2*a<p ∧ 20*b≤(7*p+1)*a ∧ (20*b=(7*p+1)*a → a=1 ∧ p%120=97) := by
  have pp := hp.two_le
  have pl : 24<p := by omega
  obtain ⟨t,dt,H⟩ := (ratio_classes _ _ _ hp (Nat.odd_iff.mpr (by omega)) ap ab.le cop away).1 has
  have tp := Nat.pos_of_dvd_of_pos dt (show 0<a+b by omega)
  have tb := Nat.le_of_dvd (show 0<a+b by omega) dt
  have common : 4*(a*b)≤1+p*(a+b) := by
    rcases H with h|h
    · have h' := Nat.le_of_dvd (show 0<p+t by omega) h
      have z := Nat.mul_le_mul_left p (show 1≤a+b by omega)
      have z' := Nat.mul_le_mul_right (a+b-1) (show 1≤p by omega)
      have eq : a+b-1+1=a+b := by omega
      nlinarith only [h',tb,z',congrArg (fun w : ℕ => p*w) eq,eq]
    · exact (Nat.le_of_dvd (show 0<1+p*t by omega) h).trans (by nlinarith only [Nat.mul_le_mul_left p tb])
  have small : 2*a<p := by
    by_contra! h
    have u := Nat.mul_le_mul_right (a+b) h
    have v := Nat.mul_le_mul_left a (show a+1≤b by omega)
    nlinarith only [common,u,v,ap]
  refine ⟨small,?_⟩
  rcases H with h|⟨m,hm⟩
  · have low := Nat.le_of_dvd (show 0<p+t by omega) h
    have u := Nat.mul_le_mul_right b (show 1≤a by omega)
    have v := Nat.mul_le_mul_right p (show 1≤a by omega)
    have w := Nat.mul_lt_mul_of_pos_left (show 17<p by omega) ap
    have strict : 20*b<(7*p+1)*a := by nlinarith only [u,v,w,low,tb]
    exact ⟨strict.le,fun h => False.elim (strict.ne h)⟩
  · obtain ⟨k,hk⟩ := dt
    have kp : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
    obtain ⟨u,ur,tr,hu|ht,R,S⟩ := second_class _ _ _ _ _ _ (by omega : p%8=1) ap (by omega : 0<b) tp kp hk hm
    · have ub := Nat.mul_le_mul_left b hu
      have tk := Nat.mul_le_mul_right k (show 3≤t by omega)
      have strict : 20*b<(7*p+1)*a := by
        nlinarith only [ub,tk,hk,R,Nat.mul_pos hp.pos ap]
      exact ⟨strict.le,fun h => False.elim (strict.ne h)⟩
    · have ub := Nat.mul_le_mul_left b (show 3≤u by omega)
      have tk := Nat.mul_le_mul_right k ht
      refine ⟨by nlinarith only [ub,tk,hk,R],?_⟩
      intro equality
      have U : u=3 := by
        by_contra! bad
        have h := Nat.mul_lt_mul_of_pos_left (show 3<u by omega) (show 0<b by omega)
        nlinarith only [equality,h,tk,hk,R]
      have T : t=7 := by
        by_contra! bad
        have h := Nat.mul_lt_mul_of_pos_right (show 7<t by omega) kp
        nlinarith only [equality,h,ub,hk,R]
      rw [U,T] at S
      have five : a^2*m=5 := by nlinarith only [S]
      have dvd : a^2 ∣ 5 := ⟨m,five.symm⟩
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 dvd with A|A
      · have a1 : a=1 := (Nat.pow_left_inj (by decide : 2≠0)).1 (by simpa using A)
        refine ⟨a1,?_⟩
        rw [a1,T] at hm
        have m5 : m=5 := by simpa [a1] using five
        rw [m5] at hm
        omega
      · have small : a≤2 := by nlinarith only [A,sq_nonneg ((a:ℤ)-3)]
        interval_cases a <;> contradiction

/-- The upper envelope is attained throughout one reduced progression. -/
theorem envelope_iff (p : ℕ) (hp : p.Prime) (pr : p%24=1) :
    (∃ a b : ℕ, 0<a ∧ a<b ∧ a.Coprime b ∧ ¬p ∣ a*b ∧ HasRatio p a b ∧
      20*b=(7*p+1)*a) ↔ p%120=97 := by
  constructor
  · rintro ⟨a,b,ap,ab,cp,away,h,eq⟩
    exact ((ratio_envelope p a b hp pr ap ab cp away h).2.2 eq).2
  · intro pp
    let b := (7*p+1)/20
    have eq : 20*b=7*p+1 := by dsimp [b]; omega
    have ab : 1<b := by omega
    have away : ¬p ∣ 1*b := by simpa using Nat.not_dvd_of_pos_of_lt (by omega : 0<b) (by omega : b<p)
    refine ⟨1,b,by decide,ab,by simp,away,?_,by omega⟩
    apply (ratio_classes _ _ _ hp (Nat.odd_iff.mpr (by omega)) (by decide) ab.le (by simp) away).2
    exact ⟨7,by omega,Or.inr ⟨5,by nlinarith only [eq]⟩⟩

/-- Each admissible ratio can be realized by a strict solution whose
first denominator is at least a times the least quadratic nonresidue. -/
theorem ratio_first_lower (p a b l : ℕ) (hp : p.Prime) (pr : p%24=1)
    (small : ∀ v : ℕ, 0<v → v<l → jacobiSym v p=1) (lp : l≤p)
    (ap : 0<a) (ab : a<b) (cop : a.Coprime b) (away : ¬p ∣ a*b) (has : HasRatio p a b) :
    ∃ x y z, a*l≤x ∧ Sol p x y z := by
  have pp := hp.pos
  have bp : 0<b := by omega
  have p4 : p%4=1 := by omega
  have neg := arbitrary_pair_character p a b hp (by omega) ap ab cop away has
  have lb : l≤b := by
    by_contra! h
    rw [Nat.cast_mul,jacobiSym.mul_left,small a ap (by omega),small b bp h] at neg
    contradiction
  obtain ⟨t,dt,H⟩ := (ratio_classes _ _ _ hp (Nat.odd_iff.mpr (by omega)) ap ab.le cop away).1 has
  have tp := Nat.pos_of_dvd_of_pos dt (show 0<a+b by omega)
  obtain ⟨k,hk⟩ := dt
  have kp : 0<k := by by_contra! h; simp [show k=0 by omega] at hk; omega
  rcases H with ⟨m,hm⟩|⟨m,hm⟩
  · have mp : 0<m := by by_contra! h; simp [show m=0 by omega] at hm; omega
    let w := a*b*m
    let g := p*k*m
    have wp : 0<w := by dsimp [w]; positivity
    have gp : 0<g := by dsimp [g]; positivity
    apply ordered_lower p w g a b _ hp p4 wp gp ap ab
    · have hq : (p:ℚ)+t=4*(a*b)*m := by exact_mod_cast hm
      have sk : (a:ℚ)+b=t*k := by exact_mod_cast hk
      dsimp [w,g]
      push_cast
      field_simp
      nlinarith only [congrArg (fun v : ℚ => v*k) hq,sk]
    · exact (Nat.mul_le_mul_left a lb).trans (Nat.le_mul_of_pos_right _ mp)
    · have pg : p≤g := (Nat.le_mul_of_pos_right _ kp).trans (Nat.le_mul_of_pos_right _ mp)
      simpa [mul_comm] using Nat.mul_le_mul_left a (lp.trans pg)
  · have mp : 0<m := by by_contra! h; simp [show m=0 by omega] at hm
    have mneg : jacobiSym m p= -1 := by
      have eq : (4*((a*b:ℕ):ℤ)*m) ≡ 1 [ZMOD p] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-(t:ℤ),?_⟩
        have h : 1+(p:ℤ)*t=4*((a*b:ℕ):ℤ)*m := by exact_mod_cast hm
        linarith
      have jac := jacobiSym.mod_left' eq
      have four : jacobiSym 4 p=1 := by
        have cp := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (show p%2=1 by omega))
        simpa using jacobiSym.sq_one' (a:=2) (b:=p) (by change Nat.gcd 2 p=1; exact cp)
      rw [jacobiSym.mul_left,jacobiSym.mul_left,four,neg,jacobiSym.one_left] at jac
      linarith
    have lm : l≤m := by by_contra! h; have := small m mp h; omega
    let w := p*(a*b*m)
    let g := k*m
    have wp : 0<w := by dsimp [w]; positivity
    have gp : 0<g := by dsimp [g]; positivity
    apply ordered_lower p w g a b _ hp p4 wp gp ap ab
    · have hq : 1+(p:ℚ)*t=4*(a*b)*m := by exact_mod_cast hm
      have sk : (a:ℚ)+b=t*k := by exact_mod_cast hk
      dsimp [w,g]
      push_cast
      field_simp
      nlinarith only [congrArg (fun v : ℚ => v*k) hq,congrArg (fun v : ℚ => p*v) sk]
    · exact ((Nat.mul_le_mul_left a lb).trans (Nat.le_mul_of_pos_right _ mp)).trans
        (Nat.le_mul_of_pos_left _ pp)
    · have mg : m≤g := Nat.le_mul_of_pos_left _ kp
      simpa [mul_comm] using Nat.mul_le_mul_left a (lm.trans mg)

/-- A finite global congruence search with both ratio parameters bounded.
The nonresidue may be chosen as the least positive nonresidue of p. -/
theorem bounded_global_cover (p l : ℕ) (hp : p.Prime) (pr : p%24=1)
    (small : ∀ v : ℕ, 0<v → v<l → jacobiSym v p=1) (lp : l≤p) :
    (∃ x y z, Sol p x y z) ↔ ∃ a b t : ℕ, 0<a ∧ a<b ∧ a.Coprime b ∧
      ¬p ∣ a*b ∧ 2*(a*l)<p ∧ 22*(p+1)≤23*(p-2*(a*l)+1)^2 ∧
      20*b≤(7*p+1)*a ∧ t ∣ a+b ∧ (4*(a*b) ∣ p+t ∨ 4*(a*b) ∣ 1+p*t) := by
  have p4 : p%4=1 := by omega
  rw [global_ratio_cover p hp p4]
  constructor
  · rintro ⟨a,b,t,ap,ab,cop,away,dt,H⟩
    have has := (ratio_classes _ _ _ hp (Nat.odd_iff.mpr (by omega)) ap ab.le cop away).2 ⟨t,dt,H⟩
    obtain ⟨x,y,z,low,sol⟩ := ratio_first_lower p a b l hp pr small lp ap ab cop away has
    have pp := hp.two_le
    have ub := first_below_half p x y z hp (by omega) sol
    have gap := hard_sharp_gap p x y z hp pr sol
    have power := Nat.pow_le_pow_left (show p-2*x+1≤p-2*(a*l)+1 by omega) 2
    exact ⟨a,b,t,ap,ab,cop,away,by omega,gap.trans (Nat.mul_le_mul_left 23 power),
      (ratio_envelope _ _ _ hp pr ap ab cop away has).2.1,dt,H⟩
  · rintro ⟨a,b,t,ap,ab,cop,away,_,_,_,dt,H⟩
    exact ⟨a,b,t,ap,ab,cop,away,dt,H⟩

#print axioms bounded_global_cover
#print axioms envelope_iff
#print axioms ratio_first_lower
#print axioms ratio_envelope
#print axioms global_ratio_cover
end ErdosStrausOrdered.Ratios
