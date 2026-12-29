/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Collect
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Mixed
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Digit bounds from pencils

Over an infinite field of prime characteristic `p`, let `p ∤ r`. Vanishing over `p * r` terms for
all independent intercept choices avoiding the affine zeroes forces each digit sum below `p - 1`
(`test_degree`). Over a finite field of characteristic `p` in dimension between two and `p`
inclusive, a silent weight with exponents below the field size and final exponent zero is light
(`light_of_small`).
-/

@[expose] public section

open scoped MatrixGroups

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row

open Matrix Flags Spectral SplitPower

variable {n p k r m : ℕ} {F K : Type} [Field F] [Field K]

private lemma partial_sum (a : Fin n → K) : ∃ b : Fin n → K,
    ∀ i, (∑ j ∈ Finset.Iic i, b j) = a i := by
  let b (i : Fin n) := a i - if h : 0 < i.val then a ⟨i.val-1,by omega⟩ else 0
  refine ⟨b,?_⟩
  intro i
  induction he : i.val using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    by_cases hi : 0 < i.val
    · let j : Fin n := ⟨i.val-1,by omega⟩
      have hj : j.val = i.val - 1 := rfl
      have h : Finset.Iic i = insert i (Finset.Iic j) := by ext l; simp; omega
      rw [h, Finset.sum_insert (show i ∉ Finset.Iic j by simp; omega),
        ih _ (by omega : j.val < m) j rfl]
      unfold b; rw [dite_eq_left hi]; exact sub_add_cancel _ _
    have h : Finset.Iic i = {i} := by ext l; simp; omega
    rw [h, Finset.sum_singleton]; unfold b; rw [dite_eq_right hi, sub_zero]

private lemma rank_one (b : Fin n → K) (t : K) (i : Fin n) :
    front i (1 + t • vecMulVec (1 : Fin n → K) b) = 1 + t * ∑ j ∈ Finset.Iic i, b j := by
  let u : Set.Iic i → K := fun _ => t
  let v : Set.Iic i → K := fun j => b j.val
  have he : (1 + t • vecMulVec (1 : Fin n → K) b : Mat n K).submatrix
      (fun j : Set.Iic i => j.val) (fun j : Set.Iic i => j.val) =
      1 + replicateCol Unit u * replicateRow Unit v := by
    ext j l
    simp [Matrix.mul_apply,replicateCol,replicateRow,u,v,Matrix.one_apply,Subtype.val_inj]
  rw [front_eq,he,det_one_add_replicateCol_mul_replicateRow,
    Finset.sum_subtype (p := (· ∈ Set.Iic i)) (Finset.Iic i) (by simp) b, Finset.mul_sum]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private lemma conjugate_rank_one (u v : Fin n) (huv : u ≠ v) (b : Fin n → K)
    (hb : ∑ i, b i = 0) (hne : b ≠ 0) : ∃ A B : Mat n K,
      ∀ t : K, A * transvection u v t * B = 1 + t • vecMulVec (1 : Fin n → K) b := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hi' : b i ≠ 0 := hi
  obtain ⟨j,hj,hji⟩ : ∃ j, b j ≠ 0 ∧ j ≠ i := by
    by_contra! h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hji =>
      Classical.byContradiction (fun hne => hji (h j hne)))] at hb
    exact hi' hb
  let e : Equiv.Perm (Fin n) := Equiv.swap u i
  let σ := (Equiv.swap (e v) j) * e
  have hu : σ u = i := by
    have h : i ≠ e v := fun h => huv (e.injective ((Equiv.swap_apply_left u i).trans h))
    change Equiv.swap (e v) j (e u) = i
    rw [show e u = i from Equiv.swap_apply_left _ _, Equiv.swap_apply_of_ne_of_ne h hji.symm]
  have hv : σ v = j := Equiv.swap_apply_left _ _
  let L := Matrix.of fun x y : Fin n => if y = u then 1 else if y = v then
      (if x = j then (b j)⁻¹ else 0) else if x = σ y then 1 else if x = j then -b (σ y) / b j else 0
  let R : Mat n K := Matrix.of fun x y => if x = u then (if y = i then 1 else 0)
      else if x = v then b y else (if y = σ x then 1 else 0) - (if y = i then 1 else 0)
  have hrow (l) (h : l ≠ u) : σ l ≠ i := fun he => h (σ.injective (he.trans hu.symm))
  have hrow' (l) (h : l ≠ v) : σ l ≠ j := fun he => h (σ.injective (he.trans hv.symm))
  have hLi (l) : L i l = if l = u then 1 else 0 := by
    by_cases h : l = u
    · simp [L,h]
    simp [L,h,hji.symm,Ne.symm (hrow l h)]
  have hdot (l) : ∑ a, b a * L a l = if l=v then 1 else 0 := by
    by_cases h : l=u
    · subst l; simp [L,hb,huv]
    by_cases h' : l=v
    · subst l; simp [L,huv.symm,mul_ite,hj]
    have h₀ := hrow' l h'
    have he (x) : b x * L x l = (if x=σ l then b x else 0) +
        if x=j then b x * (-b (σ l) / b j) else 0 := by
      by_cases h₁ : x = σ l
      · subst x; simp [L,h,h',h₀]
      simp [L,h,h',h₁,mul_ite]
    simp only [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,ite_eq_right h']
    rw [mul_div_cancel₀ _ hj,add_neg_cancel]
  have hr : R*L = 1 := by
    ext a l
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h : a = u
    · subst a; simp [R,ite_mul,hLi,eq_comm]
    by_cases h' : a = v
    · subst a; simp [R,huv,hdot,eq_comm]
    have hx := hrow a h
    have hx' := hrow' a h'
    simp only [R,Matrix.of_apply,ite_eq_right h,ite_eq_right h',sub_mul,ite_mul,zero_mul,one_mul,
      Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hLi]
    by_cases hl : l=u
    · subst l; simp [L,h]
    by_cases hl' : l=v
    · subst l; simp [L,h',huv.symm,hx']
    simp [L,hl,hl',hx',σ.injective.eq_iff]
  have hl : L*R = 1 := mul_eq_one_comm.mp hr
  refine ⟨L,R,?_⟩
  intro t
  rw [transvection,mul_add,mul_one,add_mul,hl]
  congr 1
  ext a l
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · simp [mul_single_apply_same,L,R,huv.symm]
  intro k _ hk
  rw [mul_single_apply_of_ne _ _ _ _ _ hk,zero_mul]

variable [Fact p.Prime] [CharP K p]

private lemma prime_sum (m : ℕ) : (∑ j ∈ Finset.range p, (j : K) ^ ((p - 1) * p ^ m)) ≠ 0 := by
  let ι := ZMod.castHom (dvd_refl p) K
  have hp := (Fact.out : p.Prime)
  have hm : 0 < (p-1)*p^m := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _)
  have hv (l : Fin p) (hl : l ≠ 0) : (l.val : K)^((p-1)*p^m) = 1 := by
    have hn : l.val ≠ 0 := fun h => hl (Fin.ext h)
    have hz : (l.val : ZMod p) ≠ 0 := fun h => l.isLt.not_ge (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hn) ((ZMod.natCast_eq_zero_iff _ _).mp h))
    have h := FiniteField.pow_card_sub_one_eq_one _ hz
    rw [ZMod.card] at h
    rw [pow_mul, ← map_natCast ι, ← _root_.map_pow,h,map_one,one_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (j:K)^((p-1)*p^m)) p]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin p)),Finset.sum_congr
    (g := fun _ => (1:K)) rfl (fun i hi => hv i (Finset.mem_erase.mp hi).1)]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin,Fin.val_zero,Nat.cast_zero,zero_pow hm.ne',zero_add,nsmul_eq_mul,mul_one,
    Nat.cast_sub hp.pos,Nat.cast_one,CharP.cast_eq_zero K p]
  simp

private lemma lucas_piece (a b m : ℕ) (h : b ≤ a / p ^ m % p) :
    b * p ^ m ≤ a ∧ ¬ p ∣ a.choose (b * p ^ m) := by
  have hp := (Fact.out : p.Prime)
  have ht : b ≤ a/p^m := h.trans (Nat.mod_le _ _)
  refine ⟨(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mp ht,?_⟩
  induction m generalizing a with
  | zero =>
    simp only [pow_zero,mul_one,Nat.div_one] at h ⊢
    have hm := Nat.mod_lt a hp.pos
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := b) (p := p)
    rw [Nat.mod_eq_of_lt (h.trans_lt hm),Nat.div_eq_of_lt (h.trans_lt hm)] at hc
    simp only [Nat.choose_zero_right,mul_one] at hc
    intro hd
    have he := (hc.dvd_iff (dvd_refl p)).mp hd
    exact hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt hm h) he
  | succ m ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul] at h ht
    rw [pow_succ',show b*(p*p^m) = p*(b*p^m) by ring]
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a) (k := p*(b*p^m)) (p := p)
    rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.pos] at hc
    simp only [Nat.choose_zero_right,one_mul] at hc
    exact fun hd => ih (a/p) h ht ((hc.dvd_iff (dvd_refl p)).mp hd)

private lemma power_sum (m : ℕ) (hr : ¬ p ∣ r) :
    (∑ j ∈ Finset.range (p * r), (j : K) ^ ((p - 1) * p ^ m)) ≠ 0 := by
  have hv (s : ℕ) : (∑ j ∈ Finset.range (p*s), (j:K)^((p-1)*p^m)) =
      (s:K) * (∑ j ∈ Finset.range p, (j:K)^((p-1)*p^m)) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ,Finset.sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      simp only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K p,zero_mul,zero_add]
  rw [hv]
  exact mul_ne_zero (mt (CharP.cast_eq_zero_iff K p r).mp hr) (prime_sum m)

variable [Infinite K]

/-- Over an infinite field of prime characteristic `p` with `p ∤ r`, if the pencil sum of `p * r`
terms vanishes for all intercepts avoiding the affine zeroes, each digit sum is strictly below `p -
1`. -/
theorem test_degree (S : Finset (Fin n)) (e : Fin n → ℕ) (hr : ¬ p ∣ r)
    (hz : ∀ a : Fin n → K, (∀ i ∈ S, ∀ j ∈ Finset.range (p * r), a i + j ≠ 0) →
      ∑ j ∈ Finset.range (p * r), ∏ i ∈ S, (a i + j) ^ e i = 0) (m : ℕ) :
    ∑ i ∈ S, e i / p ^ m % p < p - 1 := by
  by_contra! h
  obtain ⟨b,hb,hbs⟩ := allocate S (fun i => e i / p^m % p) (p-1) h
  let t (i : Fin n) := e i - b i * p^m
  have ht (i) (hi : i ∈ S) : t i ≤ e i ∧ ¬p ∣ (e i).choose (t i) := by
    obtain ⟨hv,hw⟩ := lucas_piece (p := p) (e i) (b i) m (hb i hi)
    exact ⟨Nat.sub_le _ _,by unfold t; rw [Nat.choose_symm hv]; exact hw⟩
  have hs : ∑ i ∈ S, (e i - t i) = (p-1)*p^m := by
    rw [← hbs,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => Nat.sub_sub_self (lucas_piece (p := p) _ _ m (hb i hi)).1
  apply power_sum (p := p) (K := K) m hr
  have he := many (p := p) (s := Finset.range (p*r)) (fun _ => (1:K)) (fun j => (j:K))
    (fun _ _ => one_ne_zero) e t S ht (fun _ => 1) (by
      intro a ha; simpa only [one_mul,mul_one] using hz a (by simpa using ha))
  simpa only [one_pow,one_mul,Finset.prod_pow_eq_pow_sum,hs] using he

private lemma rank_test (u v : Fin n) (huv : u ≠ v) (l : Fin n) (hl : ∀ i, i ≤ l)
    (e : Fin n → ℕ) (hel : e l = 0)
    (h : Null (fun j => transvection u v (j : K)) p (weight e)) : Light p e := by
  classical
  intro m
  have hp := (Fact.out : p.Prime)
  apply lt_trans _ (Nat.sub_lt hp.pos (by decide : 0 < 1))
  apply test_degree (K := K) (r := 1) _ _ hp.not_dvd_one _ m
  intro a ha
  let c (i : Fin n) := if i = l then 0 else (a i)⁻¹
  have hne (i) : a i ≠ 0 := by
    simpa using ha i (Finset.mem_univ i) 0 (Finset.mem_range.mpr (by simpa using hp.pos))
  obtain ⟨b,hb⟩ := partial_sum c
  have hz : ∑ i, b i = 0 := by
    have h₀ : Finset.Iic l = Finset.univ := by ext i; simp [hl i]
    simpa [c,h₀] using hb l
  have hn : b ≠ 0 := by
    intro he
    have aux (i : Fin n) : i = l := by
      by_contra hi
      have h₀ := hb i
      simp [he,c,hi] at h₀
      exact hne i h₀.symm
    exact huv ((aux u).trans (aux v).symm)
  obtain ⟨A,B,hAB⟩ := conjugate_rank_one u v huv b hz hn
  let w := ∏ i, a i ^ e i
  have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hne i))
  rw [mul_one]
  apply (mul_eq_zero.mp (show w * (∑ j ∈ Finset.range p, ∏ i,
    (a i + j) ^ e i) = 0 from ?_)).resolve_left hw
  rw [Finset.mul_sum]
  have H := h A B
  have h' : (∑ j ∈ Finset.range p, weight e (A * transvection u v (j:K) * B)) = 0 := H
  suffices w * (∑ j ∈ Finset.range p, weight e (A * transvection u v (j:K) * B)) =
      (∑ j ∈ Finset.range p, ∏ i, (a i + j) ^ e i) by
    rw [h',mul_zero] at this
    exact (Finset.mul_sum _ _ _).symm.trans (by rw [← this,mul_zero])
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hAB,weight,show w = ∏ i, a i ^ e i from rfl,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rank_one,hb,← mul_pow]
  by_cases hi : i=l
  · subst i; simp [hel]
  unfold c; rw [ite_eq_right hi,mul_add,mul_one,mul_left_comm,mul_inv_cancel₀ (hne i),mul_one]

/-- Over a finite field of size `p ^ k` and characteristic `p` in dimension `2 ≤ n ≤ p`, a silent
weight with exponents below the field size and last exponent zero is light. -/
theorem light_of_small [Finite F] [CharP F p] {e : Fin n → ℕ} (hn : 2 ≤ n) (hpn : n ≤ p)
    (hq : Nat.card F = p ^ k) (he : ∀ i, e i < Nat.card F) (hs : Silent p F e)
    (l : Fin n) (hl : ∀ i, i ≤ l) (hel : e l = 0) : Light p e := by
  classical
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  have huv : u ≠ v := by intro h; have : (0:ℕ) = 1 := congrArg Fin.val h; omega
  let A := Matrix.SpecialLinearGroup.transvection huv (1:F)
  let π := QuotientGroup.mk' (Subgroup.center SL(n, F))
  have hA (j : ℕ) : (A ^ j).val = transvection u v (j:F) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Matrix.SpecialLinearGroup.coe_mul,ih,Nat.cast_succ]
      exact transvection_mul_transvection_same _ _ huv _ _
  have ho : orderOf (π A) = p := by
    apply orderOf_eq_prime
    · rw [← _root_.map_pow,show A^p = 1 from Subtype.ext (by
        rw [hA,CharP.cast_eq_zero F p,transvection_zero,
          Matrix.SpecialLinearGroup.coe_one]),_root_.map_one]
    intro h
    have hz : A ∈ Subgroup.center SL(n, F) := (QuotientGroup.eq_one_iff _).mp h
    obtain ⟨c,_,hc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
    have he := congrArg (fun B : Mat n F => B u v) hc
    change scalar _ c u v = transvection u v (1:F) u v at he
    simp [scalar_apply,transvection,huv] at he
  have hm : Missing p (π A) := by
    intro y hy
    rw [ho] at hy
    obtain ⟨B,hB⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(n, F)) (y^(orderOf y/(p*p)))
    have hbo : orderOf (π B) = p*p := by rw [show π B = _ from hB,
      orderOf_pow_orderOf_div (orderOf_pos y).ne' hy]
    let U := B ^ Nat.card Fˣ
    have hnc : ¬p ∣ Nat.card Fˣ := by
      rw [Nat.card_units]
      intro h
      have hq' : p ∣ Nat.card F := by
        by_cases hk : k=0
        · rw [hk,pow_zero] at hq; exact ((Finite.one_lt_card (α := F)).ne hq.symm).elim
        rw [hq]; exact dvd_pow_self _ hk
      have hu := Nat.dvd_sub hq' h
      rw [show Nat.card F - (Nat.card F-1) = 1 by have := Nat.card_pos (α := F); omega] at hu
      exact (Fact.out : p.Prime).not_dvd_one hu
    have hco : (orderOf (π B)).Coprime (Nat.card Fˣ) := by
      rw [hbo]; have h := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnc; exact h.mul_left h
    have huo : orderOf (π U) = p*p := by unfold U; rw [map_pow,hco.orderOf_pow,hbo]
    have hu : U ^ (p*p) = 1 := by
      have hz : B ^ (p*p) ∈ Subgroup.center SL(n, F) := (QuotientGroup.eq_one_iff _).mp (by
        change π (B ^ _) = _; rw [map_pow, ← hbo, pow_orderOf_eq_one])
      unfold U; rw [← pow_mul,mul_comm,pow_mul]; apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_pow,
        Matrix.SpecialLinearGroup.eq_scalar_center_equiv_rootsOfUnity ⟨_,hz⟩,
        ← map_pow,← Units.val_pow_eq_pow_val,pow_card_eq_one',Units.val_one,
          map_one,Matrix.SpecialLinearGroup.coe_one]
    let T := linSL n F U
    have : NeZero n := ⟨by omega⟩
    have : CharP (Module.End F (Fin n → F)) p := charP_of_injective_algebraMap' F p
    have hn' : (T - 1)^(p*p) = 0 := by
      rw [← sq,sub_pow_char_pow_of_commute p 2 (Commute.one_right T),sq, one_pow]
      unfold T; rw [← map_pow,hu,map_one,sub_self]
    have hker := Module.End.ker_pow_le_ker_pow_finrank (T-1) (p*p)
    rw [hn',LinearMap.ker_zero,top_le_iff,LinearMap.ker_eq_top,
      Module.finrank_pi,Fintype.card_fin] at hker
    have hpow := pow_eq_zero_of_le hpn hker
    rw [sub_pow_char_of_commute p (Commute.one_right T),one_pow,sub_eq_zero] at hpow
    have hU : U ^ p = 1 := by
      apply Subtype.ext; apply Matrix.toLin'.injective
      exact (show linSL n F (U ^ p) = linSL n F 1 by rw [map_pow,map_one]; exact hpow)
    have hlt := orderOf_le_of_pow_eq_one (Fact.out : p.Prime).pos
      (show π U ^ p = 1 by rw [← map_pow,hU,map_one])
    rw [huo] at hlt
    exact (Nat.mul_lt_mul_of_pos_left (Fact.out : p.Prime).one_lt (Fact.out : p.Prime).pos).not_ge
      (by simpa using hlt)
  let L := AlgebraicClosure F
  let : CharP L p := charP_of_injective_algebraMap' F p
  apply rank_test (K := L) u v huv l hl e hel
  intro X Y
  have h := Jet.extend_silent hq (algebraMap F L) he hs A hm X Y
  rw [ho] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro j _
  rw [← map_pow,← Matrix.SpecialLinearGroup.coe_pow,hA]
  have heq : (algebraMap F L).mapMatrix (transvection u v (j:F)) = transvection u v (j:L) := by
    ext i k; change (algebraMap F L) (transvection u v (j:F) i k) = _
    simp [Matrix.transvection,Matrix.one_apply, Matrix.single_apply, apply_ite (algebraMap F L)]
  rw [heq]

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Row
