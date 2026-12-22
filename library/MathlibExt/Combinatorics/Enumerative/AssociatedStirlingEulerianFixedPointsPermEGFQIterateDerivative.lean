/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Combinatorics.AssociatedStirlingEulerian
public import MathlibExt.Combinatorics.RCyclePermCount
public import MathlibExt.Combinatorics.FixedPointFreeInvolutionWeights
public import MathlibExt.Combinatorics.UniformCycleLengthSeries
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularEulerianEqEulerian
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedStirlingEulerianSucc
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRMinusPermEGFEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionExcedanceCycleSum
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianPermEGFCycleCountEq
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRMinusAssociatedPermEGFEqExp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointFreeInvolutionEGFQEqExp
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianExpEulerianEGFPrimitive
public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFirstPointsExcedanceCycleSumNegSucc
import Mathlib.Data.Nat.Choose.Cast

/-!
# Cycle-counting excedance generating function of s-fixed-points permutations

This module proves `MetaMathlibExt.fixedPointsPermEGF_q_iterate_derivative`.

## References

* Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
  Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
  (2025), Article 25.5.7, Theorem 59.
-/

namespace MetaMathlibExt

section Helpers

open Equiv Equiv.Perm Finset

/-- Excedances of a permutation of a finite linear order. -/
private def exc {α : Type*} [Fintype α] [LinearOrder α] (σ : Perm α) : ℕ :=
  (univ.filter fun a => a < σ a).card

/-- Fixed points lie in `p` and distinct points of `p` lie in distinct cycles. -/
private def Good {α : Type*} (p : α → Prop) (σ : Perm α) : Prop :=
  (∀ a, σ a = a → p a) ∧ ∀ a b, p a → p b → σ.SameCycle a b → a = b

private instance {α : Type*} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p] :
    DecidablePred (Good p) := fun σ => by
  unfold Good
  infer_instance

/-- Weighted sum over the permutations satisfying `Good p`. -/
private noncomputable def W {R : Type*} [CommRing R] {α : Type*} [Fintype α] [LinearOrder α]
    (p : α → Prop) [DecidablePred p] (x q : R) : R :=
  ∑ σ : Perm α, if Good p σ then x ^ exc σ * q ^ cycleQuotientCount σ else 0

/-- Excedance-weighted sum over the one-cycle permutations. -/
private noncomputable def cyc {R : Type*} [CommRing R] (α : Type*) [Fintype α] [LinearOrder α]
    (x : R) : R :=
  ∑ τ : Perm α, if cycleQuotientCount τ = 1 then x ^ exc τ else 0

/-- Sums over `univ` agree for any two `Fintype` structures. -/
private theorem sum_univ_congr {ι M : Type*} [AddCommMonoid M] {i1 i2 : Fintype ι}
    {f g : ι → M} (h : ∀ x, f x = g x) :
    @Finset.sum ι M _ (@Finset.univ ι i1) f = @Finset.sum ι M _ (@Finset.univ ι i2) g := by
  rw [Subsingleton.elim i1 i2]
  exact Finset.sum_congr rfl (fun x _ => h x)

private theorem subtypeCongr_zpow {α : Type*} {P : α → Prop} [DecidablePred P]
    (τ : Perm {a // P a}) (ρ : Perm {a // ¬ P a}) (k : ℤ) :
    (τ.subtypeCongr ρ) ^ k = (τ ^ k).subtypeCongr (ρ ^ k) := by
  change (Perm.subtypeCongrHom P (τ, ρ)) ^ k = Perm.subtypeCongrHom P (τ ^ k, ρ ^ k)
  rw [← map_zpow]
  rfl

private theorem sameCycle_glue_left {α : Type*} {P : α → Prop} [DecidablePred P]
    (τ : Perm {a // P a}) (ρ : Perm {a // ¬ P a}) {a b : α} (ha : P a) (hb : P b) :
    (τ.subtypeCongr ρ).SameCycle a b ↔ τ.SameCycle ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    rw [subtypeCongr_zpow, Perm.subtypeCongr.left_apply _ _ ha] at hk
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [subtypeCongr_zpow, Perm.subtypeCongr.left_apply _ _ ha, hk]

private theorem sameCycle_glue_right {α : Type*} {P : α → Prop} [DecidablePred P]
    (τ : Perm {a // P a}) (ρ : Perm {a // ¬ P a}) {a b : α} (ha : ¬ P a) (hb : ¬ P b) :
    (τ.subtypeCongr ρ).SameCycle a b ↔ ρ.SameCycle ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Subtype.ext ?_⟩
    rw [subtypeCongr_zpow, Perm.subtypeCongr.right_apply _ _ ha] at hk
    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [subtypeCongr_zpow, Perm.subtypeCongr.right_apply _ _ ha, hk]

private theorem not_sameCycle_glue {α : Type*} {P : α → Prop} [DecidablePred P]
    (τ : Perm {a // P a}) (ρ : Perm {a // ¬ P a}) {a b : α} (ha : P a) (hb : ¬ P b) :
    ¬ (τ.subtypeCongr ρ).SameCycle a b := by
  rintro ⟨k, hk⟩
  rw [subtypeCongr_zpow, Perm.subtypeCongr.left_apply _ _ ha] at hk
  exact hb (hk ▸ ((τ ^ k) ⟨a, ha⟩).2)

private theorem cqc_eq_one_iff {β : Type*} [Fintype β] (τ : Perm β) :
    cycleQuotientCount τ = 1 ↔ Nonempty β ∧ ∀ a b, τ.SameCycle a b := by
  unfold cycleQuotientCount
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hs, ⟨c⟩⟩
    refine ⟨?_, fun a b => Quotient.exact (Subsingleton.elim (⟦a⟧ : Quotient
      (SameCycle.setoid τ)) ⟦b⟧)⟩
    induction c using Quotient.inductionOn with
    | h a => exact ⟨a⟩
  · rintro ⟨⟨a⟩, h⟩
    exact ⟨⟨fun c c' => Quotient.inductionOn₂ c c' fun a b => Quotient.sound (h a b)⟩,
      ⟨⟦a⟧⟩⟩

private theorem eq_of_cqc_one {β : Type*} [Fintype β] {τ : Perm β}
    (hτ : cycleQuotientCount τ = 1) {z : β} (hz : τ z = z) (w : β) : w = z :=
  (((cqc_eq_one_iff τ).1 hτ).2 z w).eq_of_left hz |>.symm

private theorem cqc_subtypeCongr {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    [Fintype {a // P a}] [Fintype {a // ¬ P a}]
    (τ : Perm {a // P a}) (ρ : Perm {a // ¬ P a}) :
    cycleQuotientCount (τ.subtypeCongr ρ) = cycleQuotientCount τ + cycleQuotientCount ρ := by
  unfold cycleQuotientCount
  rw [← Nat.card_sum]
  apply Nat.card_congr
  exact {
    toFun := Quotient.lift (fun a => if h : P a then
        (Sum.inl (Quotient.mk (SameCycle.setoid τ) ⟨a, h⟩) :
          Quotient (SameCycle.setoid τ) ⊕ Quotient (SameCycle.setoid ρ))
        else Sum.inr (Quotient.mk (SameCycle.setoid ρ) ⟨a, h⟩)) (by
      intro a b hab
      change (τ.subtypeCongr ρ).SameCycle a b at hab
      by_cases ha : P a <;> by_cases hb : P b
      · simp only [ha, hb, dite_true]
        exact congrArg Sum.inl (Quotient.sound ((sameCycle_glue_left τ ρ ha hb).1 hab))
      · exact absurd hab (not_sameCycle_glue τ ρ ha hb)
      · exact absurd hab.symm (not_sameCycle_glue τ ρ hb ha)
      · simp only [ha, hb, dite_false]
        exact congrArg Sum.inr (Quotient.sound ((sameCycle_glue_right τ ρ ha hb).1 hab)))
    invFun := Sum.elim
      (Quotient.lift (fun a => Quotient.mk (SameCycle.setoid (τ.subtypeCongr ρ)) a.1)
        (fun a b h => Quotient.sound ((sameCycle_glue_left τ ρ a.2 b.2).2 h)))
      (Quotient.lift (fun a => Quotient.mk (SameCycle.setoid (τ.subtypeCongr ρ)) a.1)
        (fun a b h => Quotient.sound ((sameCycle_glue_right τ ρ a.2 b.2).2 h)))
    left_inv := by
      intro c
      induction c using Quotient.inductionOn with
      | h a =>
        by_cases ha : P a
        · simp [ha]
        · simp [ha]
    right_inv := by
      rintro (c | c)
      · induction c using Quotient.inductionOn with
        | h a => simp [a.2]
      · induction c using Quotient.inductionOn with
        | h a => simp [a.2] }

private theorem exc_subtypeCongr {α : Type*} [Fintype α] [LinearOrder α] {P : α → Prop}
    [DecidablePred P] [Fintype {a // P a}] [Fintype {a // ¬ P a}]
    (τ : Perm {a // P a}) (ρ : Perm {a // ¬ P a}) :
    exc (τ.subtypeCongr ρ) = exc τ + exc ρ := by
  unfold exc
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Fintype.sum_subtype_add_sum_subtype P]
  congr 1
  · refine sum_univ_congr fun a => ?_
    rw [Perm.subtypeCongr.left_apply_subtype]
    rfl
  · refine sum_univ_congr fun a => ?_
    rw [Perm.subtypeCongr.right_apply_subtype]
    rfl

private theorem sameCycle_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) (a b : α) :
    (e.permCongr σ).SameCycle (e a) (e b) ↔ σ.SameCycle a b := by
  refine exists_congr fun k => ?_
  have h : (e.permCongr σ) ^ k = e.permCongr (σ ^ k) := by
    change (e.permCongrHom σ) ^ k = e.permCongrHom (σ ^ k)
    rw [map_zpow]
  rw [h, Equiv.permCongr_apply, e.symm_apply_apply, e.apply_eq_iff_eq]

private theorem cqc_permCongr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (σ : Perm α) : cycleQuotientCount (e.permCongr σ) = cycleQuotientCount σ := by
  unfold cycleQuotientCount
  symm
  apply Nat.card_congr
  exact Quotient.congr e (fun a b => (sameCycle_permCongr e σ a b).symm)

private theorem exc_permCongr {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β]
    [LinearOrder β] (φ : α ≃o β) (σ : Perm α) :
    exc (φ.toEquiv.permCongr σ) = exc σ := by
  unfold exc
  rw [Finset.card_filter, Finset.card_filter]
  refine Fintype.sum_equiv φ.toEquiv.symm _ _ (fun b => ?_)
  have h : (b < φ.toEquiv.permCongr σ b) ↔ (φ.toEquiv.symm b < σ (φ.toEquiv.symm b)) := by
    change b < φ (σ (φ.symm b)) ↔ φ.symm b < σ (φ.symm b)
    rw [← φ.lt_iff_lt, φ.apply_symm_apply]
  by_cases hb : b < φ.toEquiv.permCongr σ b
  · rw [ite_eq_left hb, ite_eq_left (h.1 hb)]
  · rw [ite_eq_right hb, ite_eq_right (fun h' => hb (h.2 h'))]

private theorem good_permCongr {α β : Type*} (e : α ≃ β) (p : α → Prop) (p' : β → Prop)
    (hp : ∀ a, p a ↔ p' (e a)) (σ : Perm α) : Good p' (e.permCongr σ) ↔ Good p σ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha => (hp a).2 (h1 (e a) ?_), fun a b ha hb hab => ?_⟩
    · rw [Equiv.permCongr_apply, e.symm_apply_apply, ha]
    · exact e.injective (h2 (e a) (e b) ((hp a).1 ha) ((hp b).1 hb)
        ((sameCycle_permCongr e σ a b).2 hab))
  · rintro ⟨h1, h2⟩
    refine ⟨fun b hb => ?_, fun b b' hb hb' hbb => ?_⟩
    · obtain ⟨a, rfl⟩ := e.surjective b
      rw [Equiv.permCongr_apply, e.symm_apply_apply, e.apply_eq_iff_eq] at hb
      exact (hp a).1 (h1 a hb)
    · obtain ⟨a, rfl⟩ := e.surjective b
      obtain ⟨a', rfl⟩ := e.surjective b'
      rw [sameCycle_permCongr] at hbb
      rw [h2 a a' ((hp a).2 hb) ((hp a').2 hb') hbb]

private theorem W_congr {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (φ : α ≃o β) (p : α → Prop) [DecidablePred p] (p' : β → Prop)
    [DecidablePred p'] (hp : ∀ a, p a ↔ p' (φ a)) (x q : R) : W p x q = W p' x q := by
  unfold W
  refine Fintype.sum_equiv φ.toEquiv.permCongr _ _ (fun σ => ?_)
  have hg := good_permCongr φ.toEquiv p p' hp σ
  rw [exc_permCongr, cqc_permCongr]
  by_cases h : Good p σ
  · rw [ite_eq_left h, ite_eq_left (hg.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hg.1 h'))]

private theorem cyc_congr {R : Type*} [CommRing R] {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] (φ : α ≃o β) (x : R) : cyc α x = cyc β x := by
  unfold cyc
  refine Fintype.sum_equiv φ.toEquiv.permCongr _ _ (fun σ => ?_)
  rw [exc_permCongr, cqc_permCongr]

private theorem initial_iff {m k : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (hp : ∀ i j, p i → ¬ p j → i < j) (hk : Fintype.card {i // p i} = k) (i : Fin m) :
    p i ↔ (i : ℕ) < k := by
  rw [Fintype.card_subtype] at hk
  have hdown : ∀ i j, p i → j ≤ i → p j := by
    intro i j hi hji
    by_contra hj
    exact absurd (hp i j hi hj) (not_lt.2 hji)
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ univ.filter p := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdown i j hi (Finset.mem_Iic.1 hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic, hk] at this
    omega
  · intro hi
    by_contra hni
    have hsub : univ.filter p ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Iio.2 (hp j i hj hni)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio, hk] at this
    omega

private theorem W_norm {R : Type*} [CommRing R] {α : Type*} [Fintype α] [LinearOrder α]
    (p : α → Prop) [DecidablePred p] (hp : ∀ a b, p a → ¬ p b → a < b)
    {m k : ℕ} (hm : Fintype.card α = m) (hk : Fintype.card {a // p a} = k) (x q : R) :
    W p x q = W (fun i : Fin m => (i : ℕ) < k) x q := by
  let φ := (Fintype.orderIsoFinOfCardEq α hm).symm
  refine W_congr φ p _ (fun a => ?_) x q
  have hk' : Fintype.card {i // p (φ.symm i)} = k := by
    rw [← hk]
    exact Fintype.card_congr (φ.symm.toEquiv.subtypeEquiv (fun _ => Iff.rfl))
  have := initial_iff (fun i => p (φ.symm i))
    (fun i j hi hj => φ.symm.lt_iff_lt.1 (hp _ _ hi hj)) hk' (φ a)
  simpa only [OrderIso.symm_apply_apply] using this

private theorem cyc_norm {R : Type*} [CommRing R] {α : Type*} [Fintype α] [LinearOrder α]
    {m : ℕ} (hm : Fintype.card α = m) (x : R) : cyc α x = cyc (Fin m) x :=
  cyc_congr (Fintype.orderIsoFinOfCardEq α hm).symm x

private theorem mem_insert_cycSet {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    {d : α} {T : Finset α} (hT : (univ.filter fun a => σ.SameCycle d a).erase d = T) (a : α) :
    a ∈ insert d T ↔ σ.SameCycle d a := by
  subst hT
  rw [Finset.insert_erase (Finset.mem_filter.2 ⟨Finset.mem_univ _, SameCycle.refl _ _⟩)]
  simp

private theorem sum_split {α : Type*} [Fintype α] [DecidableEq α] {M : Type*}
    [AddCommMonoid M] (d : α) (Φ : Perm α → M) :
    ∑ σ, Φ σ = ∑ T ∈ (univ.erase d).powerset,
      ∑ τ : Perm {a // a ∈ insert d T}, ∑ ρ : Perm {a // a ∉ insert d T},
        if cycleQuotientCount τ = 1 then Φ (τ.subtypeCongr ρ) else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := (univ.erase d).powerset)
    (g := fun σ => (univ.filter fun a => σ.SameCycle d a).erase d)
    (fun σ _ => Finset.mem_powerset.2 (Finset.erase_subset_erase d (Finset.subset_univ _)))]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hdT : d ∉ T := fun h => by
    have := Finset.mem_powerset.1 hT h
    simp at this
  rw [← Fintype.sum_prod_type' (fun τ ρ => if cycleQuotientCount τ = 1 then
    Φ (Perm.subtypeCongr τ ρ) else 0), ← Finset.sum_filter]
  symm
  have h1 : ∀ σ ∈ univ.filter (fun σ : Perm α =>
      (univ.filter fun a => σ.SameCycle d a).erase d = T),
      ∀ a, σ a ∈ insert d T ↔ a ∈ insert d T := by
    intro σ hσ a
    have hσ' := (Finset.mem_filter.1 hσ).2
    rw [mem_insert_cycSet hσ', mem_insert_cycSet hσ', sameCycle_apply_right]
  refine Finset.sum_bij' (fun pr _ => pr.1.subtypeCongr pr.2)
    (fun σ hσ => (σ.subtypePerm (h1 σ hσ), σ.subtypePerm (fun a => not_congr (h1 σ hσ a))))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro pr hpr
    have hτ := (cqc_eq_one_iff pr.1).1 (Finset.mem_filter.1 hpr).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hset : (univ.filter fun a => (pr.1.subtypeCongr pr.2).SameCycle d a) =
        insert d T := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha : a ∈ insert d T
      · simp only [ha, iff_true]
        exact (sameCycle_glue_left pr.1 pr.2 (Finset.mem_insert_self d T) ha).2 (hτ.2 _ _)
      · simp only [ha, iff_false]
        exact not_sameCycle_glue pr.1 pr.2 (Finset.mem_insert_self d T) ha
    rw [hset, Finset.erase_insert hdT]
  · intro σ hσ
    have hσ' := (Finset.mem_filter.1 hσ).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine (cqc_eq_one_iff _).2 ⟨⟨⟨d, Finset.mem_insert_self d T⟩⟩, fun a b => ?_⟩
    rw [sameCycle_subtypePerm]
    have ha := (mem_insert_cycSet hσ' a).1 a.2
    have hb := (mem_insert_cycSet hσ' b).1 b.2
    exact ha.symm.trans hb
  · intro pr _
    ext a
    · simp [Perm.subtypePerm_apply]
    · simp [Perm.subtypePerm_apply, Perm.subtypeCongr.right_apply_subtype]
  · intro σ _
    ext a
    by_cases ha : a ∈ insert d T
    · simp [Perm.subtypeCongr.left_apply _ _ ha]
    · simp [Perm.subtypeCongr.right_apply _ _ ha]

private theorem good_glue {α : Type*} [LinearOrder α] (p : α → Prop) {d : α}
    {T : Finset α} (hpd : p d) (hdT : d ∉ T)
    (τ : Perm {a // a ∈ insert d T}) (ρ : Perm {a // a ∉ insert d T})
    (hτ : cycleQuotientCount τ = 1) :
    Good p (τ.subtypeCongr ρ) ↔
      (∀ t ∈ T, ¬ p t) ∧ Good (fun b : {a // a ∉ insert d T} => p b) ρ := by
  have hall := ((cqc_eq_one_iff τ).1 hτ).2
  have hdZ : d ∈ insert d T := Finset.mem_insert_self d T
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht hpt => ?_, fun b hb => ?_, fun b b' hb hb' hbb => ?_⟩
    · have htZ : t ∈ insert d T := Finset.mem_insert_of_mem ht
      have hdt := h2 d t hpd hpt ((sameCycle_glue_left τ ρ hdZ htZ).2 (hall _ _))
      exact hdT (hdt ▸ ht)
    · exact h1 b (by rw [Perm.subtypeCongr.right_apply_subtype, hb])
    · exact Subtype.ext (h2 b b' hb hb' ((sameCycle_glue_right τ ρ b.2 b'.2).2 hbb))
  · rintro ⟨hT, h1, h2⟩
    refine ⟨fun a ha => ?_, fun a b ha hb hab => ?_⟩
    · by_cases haZ : a ∈ insert d T
      · rw [Perm.subtypeCongr.left_apply _ _ haZ] at ha
        have hfix : τ ⟨a, haZ⟩ = ⟨a, haZ⟩ := Subtype.ext ha
        have hda : d = a := congrArg Subtype.val (eq_of_cqc_one hτ hfix ⟨d, hdZ⟩)
        exact hda ▸ hpd
      · rw [Perm.subtypeCongr.right_apply _ _ haZ] at ha
        exact h1 ⟨a, haZ⟩ (Subtype.ext ha)
    · by_cases haZ : a ∈ insert d T <;> by_cases hbZ : b ∈ insert d T
      · have had : a = d := by
          rcases Finset.mem_insert.1 haZ with h | h
          · exact h
          · exact absurd ha (hT a h)
        have hbd : b = d := by
          rcases Finset.mem_insert.1 hbZ with h | h
          · exact h
          · exact absurd hb (hT b h)
        rw [had, hbd]
      · exact absurd hab (not_sameCycle_glue τ ρ haZ hbZ)
      · exact absurd hab.symm (not_sameCycle_glue τ ρ hbZ haZ)
      · exact congrArg Subtype.val (h2 ⟨a, haZ⟩ ⟨b, hbZ⟩ ha hb
          ((sameCycle_glue_right τ ρ haZ hbZ).1 hab))

private theorem good_glue_zero {α : Type*} [LinearOrder α] (p : α → Prop)
    (hp : ∀ a, ¬ p a) {d : α} {T : Finset α} (hdT : d ∉ T)
    (τ : Perm {a // a ∈ insert d T}) (ρ : Perm {a // a ∉ insert d T})
    (hτ : cycleQuotientCount τ = 1) :
    Good p (τ.subtypeCongr ρ) ↔
      T.Nonempty ∧ Good (fun b : {a // a ∉ insert d T} => p b) ρ := by
  have hdZ : d ∈ insert d T := Finset.mem_insert_self d T
  constructor
  · rintro ⟨h1, -⟩
    refine ⟨?_, fun b hb => h1 b (by rw [Perm.subtypeCongr.right_apply_subtype, hb]),
      fun b _ hb => absurd hb (hp b)⟩
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    apply hp d (h1 d _)
    rw [Perm.subtypeCongr.left_apply _ _ hdZ]
    have hsub : ∀ z : {a // a ∈ insert d (∅ : Finset α)}, z = ⟨d, hdZ⟩ := by
      intro z
      apply Subtype.ext
      have hz := z.2
      simpa using hz
    rw [hsub (τ _)]
  · rintro ⟨⟨t, ht⟩, h1, -⟩
    refine ⟨fun a ha => ?_, fun a _ ha => absurd ha (hp a)⟩
    by_cases haZ : a ∈ insert d T
    · rw [Perm.subtypeCongr.left_apply _ _ haZ] at ha
      have hfix : τ ⟨a, haZ⟩ = ⟨a, haZ⟩ := Subtype.ext ha
      have e1 : d = a := congrArg Subtype.val (eq_of_cqc_one hτ hfix ⟨d, hdZ⟩)
      have e2 : t = a :=
        congrArg Subtype.val (eq_of_cqc_one hτ hfix ⟨t, Finset.mem_insert_of_mem ht⟩)
      exact absurd (by rw [e1, ← e2]; exact ht) hdT
    · rw [Perm.subtypeCongr.right_apply _ _ haZ] at ha
      exact h1 ⟨a, haZ⟩ (Subtype.ext ha)

private theorem W_split {R : Type*} [CommRing R] {α : Type*} [Fintype α] [LinearOrder α]
    (p : α → Prop) [DecidablePred p] {d : α} (hpd : p d) (x q : R) :
    W p x q = ∑ T ∈ (univ.filter fun a => ¬ p a).powerset,
      q * cyc {a // a ∈ insert d T} x * W (fun b : {a // a ∉ insert d T} => p b) x q := by
  have hfilt : ((univ.erase d).powerset).filter (fun T => ∀ t ∈ T, ¬ p t) =
      (univ.filter fun a => ¬ p a).powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨-, h⟩ t ht
      simpa using h t ht
    · intro h
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have ht' := (Finset.mem_filter.1 (h ht)).2
        exact Finset.mem_erase.2 ⟨fun htd => ht' (htd ▸ hpd), Finset.mem_univ _⟩
      · exact (Finset.mem_filter.1 (h ht)).2
  rw [← hfilt, Finset.sum_filter]
  unfold W
  rw [sum_split d]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hdT : d ∉ T := fun h => by
    have := Finset.mem_powerset.1 hT h
    simp at this
  unfold cyc
  by_cases hC : ∀ t ∈ T, ¬ p t
  · rw [ite_eq_left hC, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_univ_congr (fun τ => ?_)
    rw [Finset.mul_sum]
    refine sum_univ_congr (fun ρ => ?_)
    by_cases hτ : cycleQuotientCount τ = 1
    · rw [ite_eq_left hτ, ite_eq_left hτ]
      by_cases hg : Good (fun b : {a // a ∉ insert d T} => p b) ρ
      · have hG : Good p (τ.subtypeCongr ρ) := (good_glue p hpd hdT τ ρ hτ).2 ⟨hC, hg⟩
        simp only [hG, hg, ite_true, exc_subtypeCongr, cqc_subtypeCongr, hτ, pow_add,
          pow_one]
        ring
      · have hG : ¬ Good p (τ.subtypeCongr ρ) := fun h =>
          hg ((good_glue p hpd hdT τ ρ hτ).1 h).2
        simp only [hG, hg, ite_false, mul_zero]
    · simp only [hτ, ite_false, zero_mul, mul_zero]
  · rw [ite_eq_right hC]
    refine Finset.sum_eq_zero (fun τ _ => Finset.sum_eq_zero (fun ρ _ => ?_))
    by_cases hτ : cycleQuotientCount τ = 1
    · have hG : ¬ Good p (τ.subtypeCongr ρ) := fun h =>
        hC ((good_glue p hpd hdT τ ρ hτ).1 h).1
      simp only [hτ, hG, ite_true, ite_false]
    · simp only [hτ, ite_false]

private theorem W_split_zero {R : Type*} [CommRing R] {α : Type*} [Fintype α] [LinearOrder α]
    (p : α → Prop) [DecidablePred p] (hp : ∀ a, ¬ p a) (d : α) (x q : R) :
    W p x q = ∑ T ∈ (univ.erase d).powerset, if T.Nonempty then
      q * cyc {a // a ∈ insert d T} x * W (fun b : {a // a ∉ insert d T} => p b) x q
      else 0 := by
  unfold W
  rw [sum_split d]
  refine Finset.sum_congr rfl (fun T hT => ?_)
  have hdT : d ∉ T := fun h => by
    have := Finset.mem_powerset.1 hT h
    simp at this
  unfold cyc
  by_cases hC : T.Nonempty
  · rw [ite_eq_left hC, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine sum_univ_congr (fun τ => ?_)
    rw [Finset.mul_sum]
    refine sum_univ_congr (fun ρ => ?_)
    by_cases hτ : cycleQuotientCount τ = 1
    · rw [ite_eq_left hτ, ite_eq_left hτ]
      by_cases hg : Good (fun b : {a // a ∉ insert d T} => p b) ρ
      · have hG : Good p (τ.subtypeCongr ρ) :=
          (good_glue_zero p hp hdT τ ρ hτ).2 ⟨hC, hg⟩
        simp only [hG, hg, ite_true, exc_subtypeCongr, cqc_subtypeCongr, hτ, pow_add,
          pow_one]
        ring
      · have hG : ¬ Good p (τ.subtypeCongr ρ) := fun h =>
          hg ((good_glue_zero p hp hdT τ ρ hτ).1 h).2
        simp only [hG, hg, ite_false, mul_zero]
    · simp only [hτ, ite_false, zero_mul, mul_zero]
  · rw [ite_eq_right hC]
    refine Finset.sum_eq_zero (fun τ _ => Finset.sum_eq_zero (fun ρ _ => ?_))
    by_cases hτ : cycleQuotientCount τ = 1
    · have hG : ¬ Good p (τ.subtypeCongr ρ) := fun h =>
        hC ((good_glue_zero p hp hdT τ ρ hτ).1 h).1
      simp only [hτ, hG, ite_true, ite_false]
    · simp only [hτ, ite_false]

private theorem card_insert_type {α : Type*} [DecidableEq α] {d : α}
    {T : Finset α} [Fintype {a // a ∈ insert d T}] (hdT : d ∉ T) :
    Fintype.card {a // a ∈ insert d T} = T.card + 1 := by
  rw [Fintype.card_coe, Finset.card_insert_of_notMem hdT]

private theorem card_compl_type {N : ℕ} {d : Fin N} {T : Finset (Fin N)}
    [Fintype {a // a ∉ insert d T}] (hdT : d ∉ T) :
    Fintype.card {a // a ∉ insert d T} = N - (T.card + 1) := by
  rw [Fintype.card_congr' rfl, Fintype.card_subtype_compl, card_insert_type hdT,
    Fintype.card_fin]

/-- The recurrence obtained by removing the cycle of the point `0`. -/
private theorem W_succ {R : Type*} [CommRing R] (x q : R) (s n : ℕ) :
    W (fun i : Fin (n + s + 1) => (i : ℕ) < s + 1) x q = ∑ a ∈ range (n + 1), n.choose a •
      (q * cyc (Fin (a + 1)) x * W (fun i : Fin (n + s - a) => (i : ℕ) < s) x q) := by
  let p : Fin (n + s + 1) → Prop := fun i => (i : ℕ) < s + 1
  let d : Fin (n + s + 1) := ⟨0, by omega⟩
  have hpd : p d := by simp [p, d]
  rw [W_split p hpd]
  let U := univ.filter (fun i : Fin (n + s + 1) => ¬ p i)
  have hP : (univ.filter p).card = s + 1 := by
    simp only [p, Fin.card_filter_val_lt]
    omega
  have hU : U.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := univ) p
    rw [Finset.card_univ, Fintype.card_fin, hP] at h
    change (univ.filter fun i => ¬ p i).card = n
    omega
  have key : ∀ T ∈ U.powerset,
      q * cyc {a // a ∈ insert d T} x * W (fun b : {a // a ∉ insert d T} => p b) x q =
      q * cyc (Fin (T.card + 1)) x * W (fun i : Fin (n + s - T.card) => (i : ℕ) < s) x q := by
    intro T hT
    have hTU := Finset.mem_powerset.1 hT
    have hnp : ∀ t ∈ T, ¬ p t := fun t ht => (Finset.mem_filter.1 (hTU ht)).2
    have hdT : d ∉ T := fun h => hnp d h hpd
    have hTn : T.card ≤ n := by
      have := Finset.card_le_card hTU
      omega
    rw [cyc_norm (card_insert_type hdT)]
    congr 1
    refine W_norm _ ?_ ?_ ?_ x q
    · intro a b ha hb
      change (a : Fin (n + s + 1)) < b
      rw [Fin.lt_def]
      simp only [p] at ha hb
      omega
    · rw [card_compl_type hdT]
      omega
    · rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun a : Fin (n + s + 1) => a ∉ insert d T) p), Fintype.card_subtype]
      have hset : (univ.filter fun a : Fin (n + s + 1) => a ∉ insert d T ∧ p a) =
          (univ.filter p).erase d := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_insert, not_or]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun h => hnp a h h2⟩, h2⟩
      rw [hset, Finset.card_erase_of_mem (by simpa using hpd), hP]
      omega
  rw [Finset.sum_congr rfl key, Finset.sum_powerset_apply_card
    (fun m => q * cyc (Fin (m + 1)) x * W (fun i : Fin (n + s - m) => (i : ℕ) < s) x q), hU]

/-- The recurrence for permutations without fixed points. -/
private theorem W_zero_succ {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    W (fun i : Fin (n + 1) => (i : ℕ) < 0) x q = ∑ a ∈ range (n + 1), n.choose a •
      (if a = 0 then 0 else
        q * cyc (Fin (a + 1)) x * W (fun i : Fin (n - a) => (i : ℕ) < 0) x q) := by
  classical
  let d : Fin (n + 1) := 0
  rw [W_split_zero _ (fun a => Nat.not_lt_zero _) d]
  have hU : (univ.erase d).card = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have key : ∀ T ∈ (univ.erase d).powerset,
      (if T.Nonempty then
        q * cyc {a // a ∈ insert d T} x *
          W (fun b : {a // a ∉ insert d T} => ((b : Fin (n + 1)) : ℕ) < 0) x q else 0) =
      (if T.card = 0 then 0 else
        q * cyc (Fin (T.card + 1)) x * W (fun i : Fin (n - T.card) => (i : ℕ) < 0) x q) := by
    intro T hT
    have hdT : d ∉ T := fun h => by
      have := Finset.mem_powerset.1 hT h
      simp at this
    by_cases hne : T.Nonempty
    · rw [ite_eq_left hne, ite_eq_right (Finset.card_ne_zero.2 hne)]
      rw [cyc_norm (card_insert_type hdT)]
      congr 1
      refine W_norm _ (fun a _ ha => absurd ha (Nat.not_lt_zero _)) ?_ ?_ x q
      · rw [card_compl_type hdT]
        omega
      · rw [Fintype.card_eq_zero_iff]
        exact ⟨fun b => Nat.not_lt_zero _ b.2⟩
    · have h0 : T.card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.not_nonempty_iff_eq_empty.1 hne
      rw [ite_eq_right hne, ite_eq_left h0]
  rw [Finset.sum_congr rfl key, Finset.sum_powerset_apply_card
    (fun m => if m = 0 then 0 else
      q * cyc (Fin (m + 1)) x * W (fun i : Fin (n - m) => (i : ℕ) < 0) x q), hU]

private noncomputable def wf {R : Type*} [CommRing R] (x q : R) (s m : ℕ) : R :=
  W (fun i : Fin m => (i : ℕ) < s) x q

private noncomputable def cf {R : Type*} [CommRing R] (x : R) (m : ℕ) : R := cyc (Fin m) x

private theorem wf_succ {R : Type*} [CommRing R] (x q : R) (s n : ℕ) :
    wf x q (s + 1) (n + (s + 1)) =
      ∑ a ∈ range (n + 1), n.choose a • (q * cf x (a + 1) * wf x q s (n + s - a)) :=
  W_succ x q s n

private theorem wf_zero_succ {R : Type*} [CommRing R] (x q : R) (n : ℕ) :
    wf x q 0 (n + 1) = ∑ a ∈ range (n + 1), n.choose a •
      (if a = 0 then 0 else q * cf x (a + 1) * wf x q 0 (n - a)) :=
  W_zero_succ x q n

private theorem cf_one {R : Type*} [CommRing R] (x : R) : cf x 1 = 1 := by
  unfold cf cyc
  rw [Fintype.sum_eq_single (1 : Perm (Fin 1)) (fun τ hτ => absurd (Subsingleton.elim τ 1) hτ)]
  have hc : cycleQuotientCount (1 : Perm (Fin 1)) = 1 :=
    (cqc_eq_one_iff _).2 ⟨⟨0⟩, fun a b => by rw [Subsingleton.elim a b]⟩
  have he : exc (1 : Perm (Fin 1)) = 0 := by
    unfold exc
    simp
  rw [ite_eq_left hc, he, pow_zero]

private theorem wf_zero_zero {R : Type*} [CommRing R] (x q : R) : wf x q 0 0 = 1 := by
  unfold wf W
  rw [Fintype.sum_eq_single (1 : Perm (Fin 0)) (fun τ hτ => absurd (Subsingleton.elim τ 1) hτ)]
  have hg : Good (fun i : Fin 0 => (i : ℕ) < 0) 1 :=
    ⟨fun a => a.elim0, fun a => a.elim0⟩
  have hc : cycleQuotientCount (1 : Perm (Fin 0)) = 0 := by
    unfold cycleQuotientCount
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun c => by induction c using Quotient.inductionOn with | h a => exact a.elim0⟩
  have he : exc (1 : Perm (Fin 0)) = 0 := by
    unfold exc
    simp
  rw [ite_eq_left hg, he, hc, pow_zero, pow_zero, mul_one]

private theorem natCast_mul_smul {R : Type*} [CommRing R] [Algebra ℚ R] (m : ℕ) (r : ℚ)
    (w : R) : (m : R) * (r • w) = ((m : ℚ) * r) • w := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast]
  ring

private theorem smul_mul_succ {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℚ) (w : R) (i : ℕ) :
    (r • w) * ((i : R) + 1) = (r * ((i : ℚ) + 1)) • w := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_add, map_natCast, map_one]
  ring

private theorem choose_smul {R : Type*} [CommRing R] [Algebra ℚ R] {n a : ℕ} (h : a ≤ n)
    (y : R) : ((n.factorial : ℚ)⁻¹) • (n.choose a • y) =
      ((a.factorial : ℚ)⁻¹) • (((n - a).factorial : ℚ)⁻¹) • y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, Nat.cast_choose ℚ h]
  congr 1
  have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2 : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
  have h3 : ((n - a).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp

private theorem coeff_Fs {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) (s m : ℕ) :
    PowerSeries.coeff m (permExcedanceCycleEGF
      (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
      x q) = ((m.factorial : ℚ)⁻¹) • wf x q s m := by
  rw [coeff_permExcedanceCycleEGF]
  congr 1
  rw [Finset.sum_filter]
  unfold wf W
  refine sum_univ_congr (fun σ => ?_)
  have he : excedanceCount m σ = exc σ := rfl
  by_cases h : Good (fun i : Fin m => (i : ℕ) < s) σ
  · have h' : (∀ i : Fin m, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s m σ := h
    rw [ite_eq_left h', ite_eq_left h, he]
  · have h' : ¬ ((∀ i : Fin m, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s m σ) := h
    rw [ite_eq_right h', ite_eq_right h]

private theorem coeff_Lc {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (m : ℕ) :
    PowerSeries.coeff m (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1) =
      ((m.factorial : ℚ)⁻¹) • cf x m := by
  rw [coeff_permExcedanceCycleEGF]
  congr 1
  rw [Finset.sum_filter]
  unfold cf cyc
  refine sum_univ_congr (fun σ => ?_)
  have he : excedanceCount m σ = exc σ := rfl
  by_cases h : cycleQuotientCount σ = 1
  · rw [ite_eq_left h, ite_eq_left h, he, one_pow, mul_one]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem coeff_iter {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) (s k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.derivative (R := R))^[k] (permExcedanceCycleEGF
      (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
      x q)) = ((n.factorial : ℚ)⁻¹) • wf x q s (n + k) := by
  rw [PowerSeries.coeff_iterate_derivative, coeff_Fs, natCast_mul_smul]
  congr 1
  have h := Nat.factorial_mul_ascFactorial n k
  have h0 : (n + 1).ascFactorial k ≠ 0 := fun h0 =>
    Nat.factorial_ne_zero (n + k) (by rw [← h, h0, mul_zero])
  have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h2 : ((n + 1).ascFactorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0
  rw [← h, Nat.cast_mul]
  field_simp

private theorem coeff_dLc {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (i : ℕ) :
    PowerSeries.coeff i (PowerSeries.derivative (R := R)
      (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1)) =
      ((i.factorial : ℚ)⁻¹) • cf x (i + 1) := by
  rw [PowerSeries.coeff_derivative, coeff_Lc, smul_mul_succ]
  congr 1
  have h1 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp
  push_cast
  ring

/-- Removing the cycle of `0` gives the derivative recurrence in `s`. -/
private theorem iter_succ {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s + 1] (permExcedanceCycleEGF
      (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s + 1) ∧
        FirstPointsInDistinctCycles (s + 1) n σ) x q) =
      PowerSeries.C q * PowerSeries.derivative (R := R)
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1) *
      (PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF
        (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
        x q) := by
  ext n
  rw [coeff_iter, wf_succ, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have han : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [coeff_dLc, coeff_iter, show n - a + s = n + s - a by omega, choose_smul han]
  simp only [Algebra.smul_def]
  ring

/-- The derivative equation of the generating function of permutations without fixed
points. -/
private theorem deriv_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) :
    PowerSeries.derivative (R := R) (permExcedanceCycleEGF
      (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < 0) ∧ FirstPointsInDistinctCycles 0 n σ)
      x q) =
      PowerSeries.C q * (PowerSeries.derivative (R := R)
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1) - 1) *
      permExcedanceCycleEGF
        (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < 0) ∧ FirstPointsInDistinctCycles 0 n σ)
        x q := by
  ext n
  have h1 := coeff_iter x q 0 1 n
  rw [Function.iterate_one] at h1
  rw [h1, wf_zero_succ, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have han : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [map_sub, coeff_dLc, PowerSeries.coeff_one, coeff_Fs, choose_smul han]
  by_cases ha0 : a = 0
  · subst ha0
    simp [cf_one]
  · rw [ite_eq_right ha0, ite_eq_right ha0, sub_zero]
    simp only [Algebra.smul_def]
    ring

private theorem eq_of_linear_derivative {R : Type*} [CommRing R] [Algebra ℚ R]
    (a f g : PowerSeries R) (hf : PowerSeries.derivative (R := R) f = a * f)
    (hg : PowerSeries.derivative (R := R) g = a * g)
    (h0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hp : PowerSeries.coeff n (a * f) = PowerSeries.coeff n (a * g) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        have hpn := Finset.mem_antidiagonal.mp hp
        rw [ih p.2 (by omega)]
      have h := congrArg (PowerSeries.coeff n) hf
      have h' := congrArg (PowerSeries.coeff n) hg
      rw [PowerSeries.coeff_derivative] at h h'
      have he : PowerSeries.coeff (n + 1) f * (n + 1) =
          PowerSeries.coeff (n + 1) g * (n + 1) := h.trans (hp.trans h'.symm)
      have hu : IsUnit (n + 1 : R) := by
        have hq : IsUnit (n + 1 : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
        simpa only [map_add, map_natCast, map_one] using hq.map (algebraMap ℚ R)
      exact hu.mul_right_cancel he

private theorem constantCoeff_exp_subst {R : Type*} [CommRing R] [Algebra ℚ R]
    {F : PowerSeries R} (hF : PowerSeries.constantCoeff F = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst F (PowerSeries.exp R)) = 1 := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hF,
    PowerSeries.constantCoeff_exp, map_one]

private theorem derivative_exp_subst {R : Type*} [CommRing R] [Algebra ℚ R]
    {F : PowerSeries R} (hF : PowerSeries.constantCoeff F = 0) :
    PowerSeries.derivative (R := R) (PowerSeries.subst F (PowerSeries.exp R)) =
      PowerSeries.subst F (PowerSeries.exp R) * PowerSeries.derivative (R := R) F := by
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF),
    PowerSeries.derivative_exp]

/-- The logarithmic derivative of the Eulerian series is `A(x,u) exp((x-1)u)`. -/
private theorem derivative_log_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    PowerSeries.derivative (R := R) L = permExcedanceCycleEGF (fun _ _ => True) x 1 *
      PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R) := by
  obtain ⟨A, hA⟩ : ∃ A, A = permExcedanceCycleEGF (fun _ _ => True) x 1 := ⟨_, rfl⟩
  rw [← hA] at hL ⊢
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rw [hA]
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      coeff_zero_permExcedanceCycleEGF_true x (1 : R)
  let P : PowerSeries R :=
    PowerSeries.mk fun n => ((n : ℚ)⁻¹) • PowerSeries.coeff (n - 1) A
  have hP0 : PowerSeries.constantCoeff P = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    simp
  have hP : PowerSeries.derivative (R := R) P = A := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, smul_mul_succ, Nat.add_sub_cancel]
    have h : ((n + 1 : ℕ) : ℚ)⁻¹ * ((n : ℚ) + 1) = 1 := by
      push_cast
      field_simp
    rw [h, one_smul]
  have hM := exp_eulerianEGF_primitive x P hP0 (hP.trans hA)
  rw [← hA] at hM
  have hM0 : PowerSeries.constantCoeff
      (PowerSeries.C x * P - PowerSeries.C (x - 1) * PowerSeries.X) = 0 := by
    simp [hP0]
  have hdA1 : PowerSeries.derivative (R := R) A = A * PowerSeries.derivative (R := R) L := by
    rw [← hL, derivative_exp_subst hL0]
  have hdA2 : PowerSeries.derivative (R := R) A =
      A * (PowerSeries.C x * A - PowerSeries.C (x - 1)) := by
    have h := derivative_exp_subst hM0
    rw [hM] at h
    rw [h]
    simp [Derivation.leibniz, hP, smul_eq_mul]
  have hdL : PowerSeries.derivative (R := R) L =
      PowerSeries.C x * A - PowerSeries.C (x - 1) := by
    have hu : IsUnit A :=
      PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hA0]; exact isUnit_one)
    exact hu.mul_left_cancel (hdA1.symm.trans hdA2)
  obtain ⟨E, hE⟩ : ∃ E, E =
      PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R) :=
    ⟨_, rfl⟩
  rw [← hE]
  have hE0 : PowerSeries.constantCoeff (PowerSeries.C (x - 1) * PowerSeries.X) = 0 := by
    simp
  have hdE : PowerSeries.derivative (R := R) E = E * PowerSeries.C (x - 1) := by
    rw [hE, derivative_exp_subst hE0]
    simp [Derivation.leibniz]
  have hB : A * (PowerSeries.C x - E) - PowerSeries.C (x - 1) = 0 := by
    apply eq_of_linear_derivative (PowerSeries.C x * A)
    · rw [map_sub, Derivation.leibniz, map_sub, hdE, hdA2, PowerSeries.derivative_C,
        PowerSeries.derivative_C]
      simp only [smul_eq_mul]
      ring
    · simp
    · have h1 : PowerSeries.constantCoeff E = 1 := by
        rw [hE]
        exact constantCoeff_exp_subst hE0
      simp [hA0, h1]
  rw [hdL, ← sub_eq_zero, ← hB]
  ring

/-- The generating function of permutations without fixed points is `exp(q(L - u))`. -/
private theorem fixedPointFree_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R)
    (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hLc : permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1 = L) :
    permExcedanceCycleEGF
        (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < 0) ∧ FirstPointsInDistinctCycles 0 n σ)
        x q =
      PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) *
        PowerSeries.subst (-(PowerSeries.C q * PowerSeries.X)) (PowerSeries.exp R) := by
  have h1 : PowerSeries.constantCoeff (PowerSeries.C q * L) = 0 := by simp [hL0]
  have h2 : PowerSeries.constantCoeff (-(PowerSeries.C q * PowerSeries.X)) = 0 := by simp
  apply eq_of_linear_derivative (PowerSeries.C q * (PowerSeries.derivative (R := R) L - 1))
  · rw [deriv_zero, hLc]
  · rw [Derivation.leibniz, derivative_exp_subst h1, derivative_exp_subst h2]
    simp only [smul_eq_mul, map_neg, Derivation.leibniz, PowerSeries.derivative_C,
      PowerSeries.derivative_X]
    ring
  · rw [map_mul, constantCoeff_exp_subst h1, constantCoeff_exp_subst h2, mul_one,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Fs, wf_zero_zero]
    simp

private theorem iterate_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x q : R) (s : ℕ) :
    (PowerSeries.derivative (R := R))^[s] (permExcedanceCycleEGF
      (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
      x q) =
      PowerSeries.C (q ^ s) * (PowerSeries.derivative (R := R)
        (permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1)) ^ s *
      permExcedanceCycleEGF
        (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < 0) ∧ FirstPointsInDistinctCycles 0 n σ)
        x q := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iter_succ, ih, pow_succ, pow_succ, map_mul]
    ring

end Helpers

@[expose] public section

open Polynomial

/-- **Cycle-counting excedance generating function of s-fixed-points permutations.** Let $R$ be a
commutative $\mathbb{Q}$-algebra, $x, q \in R$ and $s$ a natural number. Call a permutation
$\sigma$ of $\{0, \dots, n-1\}$ an $s$-fixed-points permutation if every fixed point of $\sigma$
is less than $s$ and any two points less than $s$ in the same cycle of $\sigma$ are equal. Write
$e(\sigma)$ for the number of $i$ with $\sigma(i) > i$ and $c(\sigma)$ for the number of cycles
of $\sigma$, fixed points included. Let $A(x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)}
u^n/n!$ over all permutations $\sigma$ of $\{0, \dots, n-1\}$, and let
$F(q,x,u) = \sum_{n \ge 0} \sum_{\sigma} x^{e(\sigma)} q^{c(\sigma)} u^n/n!$ over the
$s$-fixed-points permutations $\sigma$ of $\{0, \dots, n-1\}$. Then for every formal power series
$L$ in $u$ over $R$ with zero constant term and $\exp(L) = A(x,u)$,
$$\frac{d^s}{du^s} F(q,x,u) = q^s \left(A(x,u) \exp((x-1)u)\right)^s \exp(qL) \exp(-qu).$$

Here $\exp(qL)$ is the paper's $(A(x,u))^q$.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 59 (`jis-2025-25.5.7-thm-59`). -/
public theorem fixedPointsPermEGF_q_iterate_derivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (x q : R) (s : ℕ) (L : PowerSeries R) (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : PowerSeries.subst L (PowerSeries.exp R) =
      permExcedanceCycleEGF (fun _ _ => True) x 1) :
    (PowerSeries.derivative (R := R))^[s]
        (permExcedanceCycleEGF
          (fun n σ => (∀ i : Fin n, σ i = i → (i : ℕ) < s) ∧ FirstPointsInDistinctCycles s n σ)
          x q) =
      PowerSeries.C (q ^ s) *
        (permExcedanceCycleEGF (fun _ _ => True) x 1 *
          PowerSeries.subst (PowerSeries.C (x - 1) * PowerSeries.X) (PowerSeries.exp R)) ^ s *
        PowerSeries.subst (PowerSeries.C q * L) (PowerSeries.exp R) *
        PowerSeries.subst (-(PowerSeries.C q * PowerSeries.X)) (PowerSeries.exp R)
    := by
  have hLc : permExcedanceCycleEGF (fun _ σ => cycleQuotientCount σ = 1) x 1 = L := by
    have h := permEGF_cycleCount_eq x 1 L hL0 hL
    simpa using h
  rw [iterate_eq, hLc, derivative_log_eq x L hL0 hL, fixedPointFree_eq x q L hL0 hLc]
  ring

end

end MetaMathlibExt
