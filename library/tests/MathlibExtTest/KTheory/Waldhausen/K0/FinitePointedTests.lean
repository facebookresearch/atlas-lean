/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.KTheory.Waldhausen.K0.FinitePointed

/-!
# Finite pointed pushouts and reduced cardinality

The first diagram has an attaching map that identifies two distinct elements.
The second uses a Boolean cofiber not presented as a sum. The third evaluates
the reduced cardinality homomorphism on the actual K₀ classes of `S⁰` and its
pushout wedge and shows that the classes differ.
-/

open CategoryTheory Limits ZeroObject WaldhausenKTheory FinitePointed

namespace FinitePointedTest

private abbrev pair : FinitePointed := of (0 : Fin 2)
private abbrev triple : FinitePointed := of (0 : Fin 3)
private abbrev pointedBool : FinitePointed := of false

private def inclusion : pair ⟶ triple := homMk Fin.castSucc rfl
private def attach : pair ⟶ pointedBool := homMk (fun _ => false) rfl

private lemma inclusion_injective : Function.Injective (map inclusion) :=
  fun _ _ h => Fin.ext (congrArg (fun x : Fin 3 => x.val) h)

private lemma outside_last : (2 : Fin 3) ∉ Set.range (map inclusion) := by
  rintro ⟨a, ha⟩
  have hs : a.val = 2 := congrArg Fin.val ha
  exact (Nat.ne_of_lt a.isLt) hs

private def last : Outside inclusion := ⟨2, outside_last⟩

example : ¬ Function.Injective (map attach) := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (h rfl)

example : IsPushout attach inclusion (pushoutLeft inclusion pointedBool)
    (pushoutRight inclusion inclusion_injective attach) :=
  isPushout_complement inclusion inclusion_injective attach

example : map (pushoutRight inclusion inclusion_injective attach) 0 = Sum.inl false :=
  pushoutRight_image inclusion inclusion_injective attach 0

example : map (pushoutRight inclusion inclusion_injective attach) 1 = Sum.inl false :=
  pushoutRight_image inclusion inclusion_injective attach 1

example : map (pushoutRight inclusion inclusion_injective attach) 2 = Sum.inr last :=
  pushoutRight_outside inclusion inclusion_injective attach last

example : map (pushoutLeft inclusion pointedBool) true ≠
    map (pushoutLeft inclusion pointedBool) false :=
  (pushoutLeft_injective inclusion pointedBool).ne (by decide)

-- Give the cofiber a literal Boolean carrier rather than the carrier of the complement model.
private noncomputable def toZero : pair ⟶ (0 : FinitePointed.{0}) := (isZero_zero _).from_ _
private noncomputable def fromZero : (0 : FinitePointed.{0}) ⟶ pointedBool := homMk (fun _ => false) rfl
private def collapse : triple ⟶ pointedBool := homMk (fun b => b.val == 2) rfl

private lemma outside_eq_last (b : Outside inclusion) : b = last := by
  apply Subtype.ext
  change b.val = (2 : Fin 3)
  apply Fin.ext
  have hne0 : b.val.val ≠ 0 := fun h => b.property ⟨0, Fin.ext h.symm⟩
  have hne1 : b.val.val ≠ 1 := fun h => b.property ⟨1, Fin.ext h.symm⟩
  have hlt := b.val.isLt
  change b.val.val = 2
  omega

private noncomputable def boolCofiberIso : pushoutObj inclusion (0 : FinitePointed.{0}) ≅
    pointedBool := by
  let zeroIso : (0 : FinitePointed.{0}) ≅ singleton := (isZero_zero _).iso isZero_singleton
  let E : ((0 : FinitePointed.{0}).obj ⊕ Outside inclusion) ≃ Bool :=
    { toFun := Sum.elim (fun _ => false) (fun _ => true)
      invFun := fun b => if b then Sum.inr last else Sum.inl (0 : FinitePointed.{0}).obj.point
      left_inv := by
        rintro (a | b)
        · exact congrArg Sum.inl ((forgetToTypes.mapIso zeroIso).toEquiv.injective
            (Subsingleton.elim (α := PUnit.{1}) _ _))
        · exact congrArg Sum.inr (outside_eq_last b).symm
      right_inv := by intro b; cases b <;> rfl }
  exact ObjectProperty.isoMk _ (Pointed.Iso.mk E rfl)

private lemma boolCofiber : IsPushout toZero inclusion fromZero collapse := by
  apply (isPushout_complement inclusion inclusion_injective toZero).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) boolCofiberIso
  · simp
  · simp
  · exact hom_ext fun _ => rfl
  · apply hom_ext
    intro b
    change map boolCofiberIso.hom (map (pushoutRight inclusion inclusion_injective toZero) b) = _
    by_cases h : b ∈ Set.range (map inclusion)
    · obtain ⟨a, rfl⟩ := h
      rw [pushoutRight_image]
      change false = (a.val == 2)
      simp [Nat.ne_of_lt a.isLt]
    · have hlast : b = (2 : Fin 3) := congrArg Subtype.val (outside_eq_last ⟨b, h⟩)
      subst b
      change map boolCofiberIso.hom
        (map (pushoutRight inclusion inclusion_injective toZero) last.val) = true
      rw [pushoutRight_outside inclusion inclusion_injective toZero last]
      rfl

example : ((nonbaseCofiberEquiv inclusion_injective boolCofiber).symm last).val = true :=
  nonbaseCofiberEquiv_symm_val inclusion_injective boolCofiber last

example : K0.mk triple = K0.mk pair + K0.mk pointedBool :=
  K0.mk_eq_of_cofibrationSequence (f := inclusion) (g := collapse)
    ⟨(injections_iff inclusion).2 inclusion_injective, toZero, fromZero, boolCofiber⟩

private abbrev s0 : FinitePointed.{0} := of (none : Option PUnit)
private def base : singleton ⟶ s0 := homMk (fun _ => none) rfl
private lemma base_injective : Function.Injective (map base) := fun _ _ _ => Subsingleton.elim _ _

-- This is the pushout of the two literal basepoint inclusions into `S⁰`.
private abbrev wedge : FinitePointed := pushoutObj base s0
private abbrev wedgeLeft : s0 ⟶ wedge := pushoutLeft base s0
private noncomputable def wedgeRight : s0 ⟶ wedge := pushoutRight base base_injective base

example : IsPushout base base wedgeLeft wedgeRight := isPushout_complement base base_injective base

private lemma some_outside : (some PUnit.unit : Option PUnit) ∉ Set.range (map base) := by
  rintro ⟨_, h⟩
  change none = some PUnit.unit at h
  cases h

private def rightNonbase : Outside base := ⟨some PUnit.unit, some_outside⟩

example : map wedgeLeft (some PUnit.unit) ≠ map wedgeRight (some PUnit.unit) := by
  rw [show map wedgeRight (some PUnit.unit) = Sum.inr rightNonbase from
    pushoutRight_outside base base_injective base rightNonbase]
  exact Sum.inl_ne_inr

private def s0NonbaseEquiv : Nonbase s0 ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨some PUnit.unit, by decide⟩
  left_inv := by
    rintro ⟨x, h⟩
    cases x with
    | none => exact (h rfl).elim
    | some x => cases x; rfl
  right_inv _ := Subsingleton.elim _ _

private def outsideBaseEquiv : Outside base ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := rightNonbase
  left_inv := by
    rintro ⟨_ | ⟨⟩, h⟩
    · exact (h ⟨PUnit.unit, rfl⟩).elim
    · rfl
  right_inv _ := Subsingleton.elim _ _

private lemma s0_count : nonbaseCount s0 = 1 := (Nat.card_congr s0NonbaseEquiv).trans Nat.card_unique

private lemma wedge_count : nonbaseCount wedge = 2 := by
  calc
    nonbaseCount wedge = Nat.card (Nonbase s0 ⊕ Outside base) :=
      Nat.card_congr (nonbasePushoutEquiv base s0)
    _ = Nat.card (PUnit ⊕ PUnit) := Nat.card_congr (Equiv.sumCongr s0NonbaseEquiv outsideBaseEquiv)
    _ = 2 := by rw [Nat.card_sum, Nat.card_unique]

example : k0NonbaseCount (K0.mk s0) = 1 := by rw [k0NonbaseCount_mk, s0_count]; rfl
example : k0NonbaseCount (K0.mk wedge) = 2 := by rw [k0NonbaseCount_mk, wedge_count]; rfl

example : K0.mk s0 ≠ K0.mk wedge := by
  intro h
  have h' := congrArg k0NonbaseCount h
  rw [k0NonbaseCount_mk, k0NonbaseCount_mk, s0_count, wedge_count] at h'
  exact (by decide : (1 : ℤ) ≠ 2) h'

end FinitePointedTest
