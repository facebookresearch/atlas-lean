/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Light

/-!
# Eigenvalues in dimension four

Over a finite field of odd characteristic, consider a weight in dimension four with exponents
below the field size and no admissible split at the odd-size cuts. Two rational eigenvalues can be
chosen so that the weight fits every determinant-one diagonal matrix with those final entries,
even over an extension (`select`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Four

open Row Spectral SplitPower

variable {p k : ℕ} {e : Fin 4 → ℕ} {A B C : ℤ}

private def height (p : ℕ) (e : Fin 4 → ℕ) := (∑ i, counts (fun j => e j % p) i) % 4

private def tail (p : ℕ) (e : Fin 4 → ℕ) (i : Fin 4) := e i / p

private def OnlyEven (p : ℕ) : ℕ → (Fin 4 → ℕ) → Prop
  | 0, _ => True
  | k + 1, e => height p e % 2 = 0 ∧ OnlyEven p k (tail p e)

private lemma parity (he : height p e % 2 = 0) : Even (∑ i ∈ oddCuts 4, e i % p) := by
  have ho : oddCuts 4 = {0,2} := by decide +kernel
  rw [ho,Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),Nat.even_iff]
  simp only [height,counts,Fin.sum_univ_four] at he
  norm_num at he
  omega

private lemma split [Fact p.Prime] (hw : ∀ i, e i < p ^ k) (he : OnlyEven p k e) :
    CanSplit p (oddCuts 4) e := by
  have hp := (Fact.out : p.Prime)
  induction k generalizing e with
  | zero =>
    have hz : ∀ i, e i = 0 := fun i => Nat.eq_zero_of_le_zero (by simpa using hw i)
    exact small_split (p := p) _ e (fun i _ => by rw [hz];exact hp.pos) (by simp [hz])
  | succ k ih =>
    rw [OnlyEven] at he
    have hd (i) : tail p e i < p^k := by
      rw [tail,Nat.div_lt_iff_lt_mul hp.pos,← pow_succ]; exact hw i
    obtain ⟨r,hr,hr'⟩ := ih hd he.2
    obtain ⟨s,hs,hs'⟩ := small_split (p := p) _ _ (fun i _ => Nat.mod_lt (e i) hp.pos) (parity he.1)
    refine ⟨fun i => s i + p*r i, ?_, ?_⟩
    · intro i hi
      have h₁ := (hs i hi).1
      have h₂ := (hr i hi).1
      unfold tail at h₂
      have h₃ := h₁.trans_lt (Nat.mod_lt _ hp.pos)
      refine ⟨by simpa only [Nat.mod_add_div] using Nat.add_le_add h₁ (Nat.mul_le_mul_left p h₂),?_⟩
      have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n :=
        e i) (k := s i+p*r i) (p := p)
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h₃,Nat.add_mul_div_left _ _ hp.pos,
        Nat.div_eq_of_lt h₃,zero_add] at hc
      exact fun h => hp.not_dvd_mul (hs i hi).2 (hr i hi).2 ((hc.dvd_iff (dvd_refl p)).mp h)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hs',hr',Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.mul_sub]
    have h₁ := (hs i hi).1
    have h₂ := Nat.mul_le_mul_left p (hr i hi).1
    unfold tail at h₂ ⊢
    dsimp only at h₁ ⊢
    have := Nat.mod_add_div (e i) p
    omega

private def SingleStep (j : ℕ) (x y : ℤ) : Prop :=
  if j = 1 then (x=1 ∧ y=0) ∨ (x=0 ∧ y=1)
  else if j = 3 then (x= -1 ∧ y=0) ∨ (x=0 ∧ y= -1) else x=0 ∧ y=0

private def Single (p : ℕ) : ℕ → (Fin 4 → ℕ) → ℤ → ℤ → Prop
  | 0, _, A, B => A = 0 ∧ B = 0
  | k + 1, e, A, B => ∃ x y a b : ℤ, SingleStep (height p e) x y ∧
    Single p k (tail p e) a b ∧ A = x + p * a ∧ B = y + p * b

private def PairStep (j : ℕ) (z : ℤ) := if j = 2 then z = 1 ∨ z= -1 else z = 0

private def Pair (p : ℕ) : ℕ → (Fin 4 → ℕ) → ℤ → Prop
  | 0, _, C => C = 0
  | k + 1, e, C => ∃ z c : ℤ, PairStep (height p e) z ∧ Pair p k (tail p e) c ∧ C = z + p * c

private lemma single_zero (p k : ℕ) (e : Fin 4 → ℕ) : ∃ A, Single p k e A 0 := by
  induction k generalizing e with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (tail p e)
    let x : ℤ := if height p e = 1 then 1 else if height p e = 3 then -1 else 0
    refine ⟨x+p*a,x,0,a,0,?_,ha,rfl,by ring⟩
    unfold x SingleStep; split_ifs <;> simp

private lemma single_odd (hp : Odd p) (he : ¬ OnlyEven p k e) : ∃ A B,
    Single p k e A B ∧ B % 2 = 1 := by
  induction k generalizing e with
  | zero => exact (he trivial).elim
  | succ k ih =>
    rw [OnlyEven] at he
    have hh : height p e < 4 := Nat.mod_lt _ (by decide)
    by_cases h : height p e % 2 = 0
    · obtain ⟨a,b,hab,hb⟩ := ih (fun h' => he ⟨h,h'⟩)
      refine ⟨p*a,p*b,⟨0,0,a,b,?_,hab,by ring,by ring⟩,?_⟩
      · unfold SingleStep; rw [ite_eq_right (by omega),ite_eq_right (by omega)]; exact ⟨rfl,rfl⟩
      have hpo : (p:ℤ)%2 = 1 := by obtain ⟨l,hl⟩ := hp; omega
      rw [Int.mul_emod,hpo,hb]; decide
    obtain ⟨a,ha⟩ := single_zero p k (tail p e)
    let y : ℤ := if height p e = 1 then 1 else -1
    refine ⟨p*a,y,⟨0,y,a,0,?_,ha,by ring,by ring⟩,by unfold y; split <;> decide⟩
    unfold y SingleStep; split_ifs <;> omega

private lemma pair_cases (hp : Odd p) (k : ℕ) (e : Fin 4 → ℕ) :
    Pair p k e 0 ∨ ∃ C D, Pair p k e C ∧ Pair p k e D ∧ (C - D) % 4 = 2 := by
  induction k generalizing e with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have h := ih (tail p e)
    by_cases he : height p e = 2
    · have hne : ∃ c, Pair p k (tail p e) c := by
        rcases h with h|⟨c,d,hc,_,_⟩
        · exact ⟨0,h⟩
        exact ⟨c,hc⟩
      obtain ⟨c,hc⟩ := hne
      exact Or.inr ⟨1+p*c,-1+p*c,⟨1,c,by simp [PairStep,he],hc,rfl⟩,
        ⟨-1,c,by simp [PairStep,he],hc,rfl⟩,by omega⟩
    have hz : PairStep (height p e) 0 := by simp [PairStep,he]
    rcases h with h|⟨c,d,hc,hd,hcd⟩
    · exact Or.inl ⟨0,0,hz,h,by ring⟩
    refine Or.inr ⟨p*c,p*d,⟨0,c,hz,hc,by ring⟩,⟨0,d,hz,hd,by ring⟩,?_⟩
    have hp' : (p:ℤ)%4 = 1 ∨ (p:ℤ)%4 = 3 := by obtain ⟨l,hl⟩ := hp; omega
    rw [← mul_sub,Int.mul_emod,hcd]; rcases hp' with h|h <;> rw [h] <;> decide

private lemma choose_steps (hp : Odd p) (he : ¬ OnlyEven p k e) :
    ∃ A B C, Single p k e A B ∧ Pair p k e C ∧ (B + C) % 2 = 0 ∧
      ((B + C) = 0 ∨ (A + B + 2 * C) % 8 ≠ 0) := by
  obtain ⟨a,ha⟩ := single_zero p k e
  rcases pair_cases hp k e with hz|⟨c,d,hc,hd,hcd⟩
  · exact ⟨a,0,0,ha,hz,by decide,Or.inl rfl⟩
  obtain ⟨x,y,hxy,hy⟩ : ∃ x y, Single p k e x y ∧ (y+c)%2=0 := by
    by_cases h : c%2=0
    · exact ⟨a,0,ha,by omega⟩
    obtain ⟨x,y,hxy,hy⟩ := single_odd hp he
    exact ⟨x,y,hxy,by omega⟩
  by_cases hs : (x+y+2*c)%8=0
  · exact ⟨x,y,d,hxy,hd,by omega,Or.inr (by omega)⟩
  exact ⟨x,y,c,hxy,hc,hy,Or.inr hs⟩

variable {K : Type} [Field K]

private lemma subset (d : Fin 4 → K) (ht : ∏ i, d i = 1)
    {j : ℕ} (hj : j < 4) {x y z : ℤ} (hs : SingleStep j x y) (hp : PairStep j z) :
    ∃ S : Finset (Fin 4), S.card = j ∧ ∏ i ∈ S, d i = d 2 ^ (x + z) * d 3 ^ (y + z) := by
  have hc (S : Finset (Fin 4)) : (∏ i ∈ Sᶜ, d i) = (∏ i ∈ S, d i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [Finset.prod_compl_mul_prod,ht]
  interval_cases j
  · change x = 0 ∧ y = 0 at hs
    change z = 0 at hp
    exact ⟨∅,by simp [hs.1,hs.2,hp]⟩
  · change (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) at hs
    change z = 0 at hp
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨{2},by simp [hp]⟩
    exact ⟨{3},by simp [hp]⟩
  · change x = 0 ∧ y = 0 at hs
    change z = 1 ∨ z = -1 at hp
    have hcard : ({2,3} : Finset (Fin 4)).card = 2 := by decide
    rcases hp with rfl|rfl
    · exact ⟨{2,3},hcard,by simp [hs.1,hs.2]⟩
    exact ⟨{2,3}ᶜ,by rw [Finset.card_compl,Fintype.card_fin,hcard],
      by rw [hc]; simp [hs.1,hs.2,mul_comm]⟩
  change (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = -1) at hs
  change z = 0 at hp
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨{2}ᶜ,by rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton],
    by rw [hc]; simp [hp]⟩
  exact ⟨{3}ᶜ,by rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton],
    by rw [hc]; simp [hp]⟩

private lemma fit (d : Fin 4 → K) (ht : ∏ i, d i = 1) (h₀ : ∀ i, d i ≠ 0)
    (ha : Single p k e A B) (hc : Pair p k e C) : Fits p d k e (d 2 ^ (A + C) * d 3 ^ (B + C)) := by
  induction k generalizing e A B C with
  | zero =>
    rw [Single] at ha; rw [Pair] at hc
    simp [Fits,ha.1,ha.2,hc]
  | succ k ih =>
    obtain ⟨x,y,a,b,hxy,hab,rfl,rfl⟩ := ha
    obtain ⟨z,c,hz,hc,rfl⟩ := hc
    let m := ∑ i, counts (fun j => e j%p) i
    obtain ⟨S,hS,hprod⟩ := subset d ht (Nat.mod_lt m (by decide : 0 < 4)) hxy hz
    let w (i : Fin 4) := m / 4 + if i ∈ S then 1 else 0
    refine ⟨w,_,?_,?_,ih hab hc,?_⟩
    · change m = _
      simp only [w,Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,hS]
      exact (Nat.div_add_mod m 4).symm
    · intro i j;unfold w;split_ifs <;> omega
    have hh : charVal d w = (∏ i, d i)^(m/4) * ∏ i ∈ S, d i := by
      simp only [charVal,w,pow_add,Finset.prod_mul_distrib,Finset.prod_pow]
      congr 1
      have hfilter : (∏ i, if i ∈ S then d i else 1) = ∏ i ∈ S, d i := by
        rw [← Finset.prod_filter]; simp
      refine Eq.trans (Finset.prod_congr rfl ?_) hfilter
      intro i _; split_ifs <;> simp
    rw [hh,ht,one_pow,one_mul,hprod,mul_pow,mul_mul_mul_comm (d 2 ^ (x+z)),
      ← zpow_natCast (d 2 ^ (a+c)),← zpow_natCast (d 3 ^ (b+c)),← zpow_mul,← zpow_mul,
      ← zpow_add₀ (h₀ 2),← zpow_add₀ (h₀ 3)]
    ring_nf

private lemma solve_four (he : B % 2 = 0) (h : B = 0 ∨ (A + B) % 8 ≠ 0) :
    ∃ u v : ℤ, u * A + v * B = 0 ∧ ¬ (4 : ℤ) ∣ (u - v) := by
  rcases h with rfl | h
  · exact ⟨0,1,by ring,by decide⟩
  by_cases h₀ : (A+B)%4 = 0
  · have ha : A=2*(A/2) := by omega
    have hb : B=2*(B/2) := by omega
    refine ⟨B/2,-(A/2),?_,by omega⟩
    calc
      B/2*A + -(A/2)*B = B/2*(2*(A/2)) + -(A/2)*(2*(B/2)) := by
        congr 1
        · exact congrArg (B/2 * ·) ha
        · exact congrArg (-(A/2) * ·) hb
      _ = 0 := by ring
  exact ⟨B,-A,by ring,by omega⟩

private lemma separate {G : Type} [CommGroup G] (g : G) {d h : ℕ} {u v : ℤ}
    (hg : orderOf g = d * h) (hh : 0 < h) (hne : ¬(d : ℤ) ∣ u - v) : (g ^ u) ^ h ≠ (g ^ v) ^ h := by
  intro he
  apply hne
  apply (Int.mul_dvd_mul_iff_right (by omega : (h:ℤ) ≠ 0)).mp
  rw [← Nat.cast_mul,← hg,orderOf_dvd_iff_zpow_eq_one,sub_mul,zpow_sub,zpow_mul,zpow_mul,
    zpow_natCast,zpow_natCast,he,mul_inv_cancel]

private lemma units {F : Type} [Field F] [Finite F] (hq : Odd (Nat.card F))
    (he : B % 2 = 0) (h : B = 0 ∨ (A + B) % 8 ≠ 0) :
    ∃ (a b : Fˣ) (l : ℕ), Nat.card F - 1 ∣ 4 * l ∧ a ^ l ≠ b ^ l ∧ a ^ A * b ^ B = 1 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_units] at hg
  have hq' : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨m,hm⟩ := hq
  by_cases h4 : 4 ∣ Nat.card F - 1
  · obtain ⟨l,hl⟩ := h4
    obtain ⟨u,v,hu,hv⟩ := solve_four he h
    refine ⟨g^u,g^v,l,hl.dvd,separate g (hg.trans hl) (by omega) (by exact_mod_cast hv),?_⟩
    rw [← zpow_mul,← zpow_mul,← zpow_add,hu,zpow_zero]
  have hl : Nat.card F-1 = 2*m := by omega
  refine ⟨1,g^m,m,?_,?_,?_⟩
  · rw [hl]; exact ⟨2,by ring⟩
  · have h₀ := separate g (u := 0) (v := m) (hg.trans hl) (by omega) (by push_cast;omega)
    simpa only [zpow_zero,zpow_natCast] using h₀
  have h₀ : (g^m)^2 = 1 := by rw [← pow_mul,mul_comm m,← hl,← hg,pow_orderOf_eq_one]
  rw [one_zpow,one_mul,show B = 2*(B/2) by omega,zpow_mul,show (g^m)^(2:ℤ) = 1 by exact_mod_cast h₀,
    one_zpow]

/-- Over a field of size `p ^ k` with `p` an odd prime, a weight in dimension four with each
exponent below the field size and no odd-cut split gives two units `a, b` and an exponent `l`
separating their powers such that the weight fits every determinant-one diagonal ending in `a, b`
over any extension. -/
theorem select {F : Type} [Field F] [Finite F] [Fact p.Prime] (hp : Odd p)
    (hq : Nat.card F = p ^ k) (hw : ∀ i, e i < p ^ k) (hbad : ¬ CanSplit p (oddCuts 4) e) :
    ∃ (a b : Fˣ) (l : ℕ), Nat.card F - 1 ∣ 4 * l ∧ a ^ l ≠ b ^ l ∧
      ∀ {K : Type} [Field K] (φ : F →+* K) (d : Fin 4 → K), (∏ i, d i) = 1 →
        (∀ i, d i ≠ 0) → d 2 = φ a.val → d 3 = φ b.val → Fits p d k e 1 := by
  obtain ⟨A,B,C,ha,hc,he,h⟩ := choose_steps hp (mt (split hw) hbad)
  obtain ⟨a,b,l,hl,hab,heq⟩ := units (F := F) (A := A+C) (by rw [hq];exact hp.pow)
    he (by omega)
  refine ⟨a,b,l,hl,hab,?_⟩
  intro K _ φ d ht h₀ h₂ h₃
  have hv : d 2 ^ (A+C) * d 3 ^ (B+C) = 1 := by
    rw [h₂,h₃,← map_zpow₀,← map_zpow₀,← map_mul,← Units.val_zpow_eq_zpow_val,
      ← Units.val_zpow_eq_zpow_val,← Units.val_mul,heq,Units.val_one,map_one]
  have hfit := fit d ht h₀ ha hc
  rwa [hv] at hfit

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Four
