/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Decidability.SigmaBooleanAlgebra
import Mathlib.Order.BooleanAlgebra.Basic

/-! # Tests for Σ⁰ₙ-Boolean algebras

The two-element Boolean algebra, with `0` for the least element and every other number for the
greatest one, is a Σ⁰ₙ-Boolean algebra for every `n`. The examples check that it is not effectively
dense, as nothing lies strictly between its two elements, that `0` is its only number of the least
element, and that `{0}` is a Σ⁰ₙ-ideal of it.
-/

namespace CSLibExtTest.Computability.Decidability.SigmaBooleanAlgebra

open Cslib.Decidability Cslib.Decidability.SigmaBooleanAlgebra

-- Two numbers are equivalent when both are `0` or both are not.
private def zeroRel (x y : ℕ) : Prop :=
  (x = 0 ↔ y = 0)

private theorem equivalence_zeroRel : Equivalence zeroRel :=
  ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private abbrev zeroSetoid : Setoid ℕ :=
  Setoid.mk zeroRel equivalence_zeroRel

-- The quotient by `zeroRel` is `Bool`: the class of `x` goes to whether `x ≠ 0`.
private def toBool : Quotient zeroSetoid ≃ Bool where
  toFun := Quotient.lift (fun x ↦ decide (x ≠ 0)) fun a b (h : zeroRel a b) ↦ by
    unfold zeroRel at h
    by_cases ha : a = 0 <;> simp_all
  invFun b := Quotient.mk zeroSetoid (if b then 1 else 0)
  left_inv q := by
    induction q using Quotient.ind with
    | _ x =>
      apply Quotient.sound
      show zeroRel _ x
      unfold zeroRel
      by_cases hx : x = 0 <;> simp [hx]
  right_inv b := by
    cases b <;> rfl

private theorem toBool_mk (x : ℕ) : toBool (Quotient.mk zeroSetoid x) = decide (x ≠ 0) :=
  rfl

-- A computable predicate is in every level of the arithmetical hierarchy.
private theorem isSigma_of_computablePred {P : ℕ → Prop} (hP : ComputablePred P) :
    ∀ n, IsSigma n P
  | 0 => hP
  | n + 1 => sigma_mono (isSigma_of_computablePred hP n)

private theorem computablePred_zeroRel :
    ComputablePred fun p : ℕ ↦ zeroRel p.unpair.1 p.unpair.2 := by
  have h₁ : Primrec fun p : ℕ ↦ decide (p.unpair.1 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.fst.comp Primrec.unpair) (Primrec.const 0)).decide
  have h₂ : Primrec fun p : ℕ ↦ decide (p.unpair.2 = 0) :=
    (PrimrecRel.comp Primrec.eq (Primrec.snd.comp Primrec.unpair) (Primrec.const 0)).decide
  exact (PrimrecRel.comp Primrec.eq h₁ h₂).computablePred.of_eq fun p ↦ by
    unfold zeroRel
    exact decide_eq_decide

private theorem computable_compl :
    Computable fun a : ℕ ↦ if a = 0 then 1 else 0 :=
  (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const 0)) (Primrec.const 1)
    (Primrec.const 0)).to_comp

-- The two-element Boolean algebra as a Σ⁰ₙ-Boolean algebra.
private noncomputable def twoElement (n : ℕ) : SigmaBooleanAlgebra n where
  sup := max
  inf := min
  compl a := if a = 0 then 1 else 0
  rel := zeroRel
  computable_sup := Primrec.nat_max.to_comp
  computable_inf := Primrec.nat_min.to_comp
  computable_compl := computable_compl
  isSigma_rel := isSigma_of_computablePred computablePred_zeroRel n
  equivalence_rel := equivalence_zeroRel
  rel_sup {a b c d} hab hcd := by unfold zeroRel at *; omega
  rel_inf {a b c d} hab hcd := by unfold zeroRel at *; omega
  rel_compl {a b} hab := by
    unfold zeroRel at *
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all
  exists_booleanAlgebra := by
    refine ⟨toBool.booleanAlgebra, ?_, ?_, ?_⟩
    · intro a b
      apply toBool.injective
      show toBool (Quotient.mk zeroSetoid (max a b)) =
        toBool (toBool.symm (toBool (Quotient.mk zeroSetoid a) ⊔ toBool (Quotient.mk zeroSetoid b)))
      rw [Equiv.apply_symm_apply, toBool_mk, toBool_mk, toBool_mk]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
    · intro a b
      apply toBool.injective
      show toBool (Quotient.mk zeroSetoid (min a b)) =
        toBool (toBool.symm (toBool (Quotient.mk zeroSetoid a) ⊓ toBool (Quotient.mk zeroSetoid b)))
      rw [Equiv.apply_symm_apply, toBool_mk, toBool_mk, toBool_mk]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
    · intro a
      apply toBool.injective
      show toBool (Quotient.mk zeroSetoid (if a = 0 then 1 else 0)) =
        toBool (toBool.symm (toBool (Quotient.mk zeroSetoid a))ᶜ)
      rw [Equiv.apply_symm_apply, toBool_mk, toBool_mk]
      by_cases ha : a = 0 <;> simp [ha]

-- `x ⪯ y` holds in every Σ⁰ₙ-Boolean algebra for `y = x`, through the quotient.
example {n : ℕ} (B : SigmaBooleanAlgebra n) (x : ℕ) : B.Le x x :=
  B.le_iff_cls_le.2 le_rfl

-- In the two-element algebra, `x ⪯ y` says that `x = 0` or `y ≠ 0`.
example (n x y : ℕ) : (twoElement n).Le x y ↔ (x = 0 ∨ y ≠ 0) := by
  rw [le_iff]
  show (max x y = 0 ↔ y = 0) ↔ _
  omega

-- `0` is the only number of the least element of the two-element algebra.
example (n z : ℕ) : (twoElement n).IsZero z ↔ z = 0 := by
  rw [isZero_iff]
  constructor
  · intro h
    have h1 := (le_iff (twoElement n)).1 (h 1)
    change (max z 1 = 0 ↔ 1 = 0) at h1
    by_contra hz
    have h0 := (le_iff (twoElement n)).1 (h 0)
    change (max z 0 = 0 ↔ 0 = 0) at h0
    omega
  · rintro rfl x
    rw [le_iff]
    show (max 0 x = 0 ↔ x = 0)
    omega

-- The two-element algebra is not effectively dense: no element lies strictly between `0` and `1`.
example (n : ℕ) : ¬ (twoElement n).IsEffectivelyDense := by
  rw [isEffectivelyDense_iff]
  rintro ⟨F, -, hF⟩
  have hzero : (twoElement n).IsZero 0 := by
    rw [isZero_iff]
    intro x
    rw [le_iff]
    show (max 0 x = 0 ↔ x = 0)
    omega
  have hne : ¬ (twoElement n).rel 1 0 := by
    show ¬ (1 = 0 ↔ 0 = 0)
    omega
  obtain ⟨h₁, h₂⟩ := hF 1 0 hzero hne
  rw [lt_iff, le_iff, le_iff] at h₁ h₂
  change (max 0 (F 1) = 0 ↔ F 1 = 0) ∧ ¬ (max (F 1) 0 = 0 ↔ 0 = 0) at h₁
  change (max (F 1) 1 = 0 ↔ 1 = 0) ∧ ¬ (max 1 (F 1) = 0 ↔ F 1 = 0) at h₂
  omega

-- `{0}` is a Σ⁰ₙ-ideal of the two-element algebra: the numbers of the ideal `{⊥}`.
example (n : ℕ) : (twoElement n).IsSigmaIdeal {0} := by
  rw [isSigmaIdeal_iff]
  refine ⟨isSigma_of_computablePred ?_ n, {⊥}, ?_, ?_⟩
  · exact (PrimrecRel.comp Primrec.eq Primrec.id (Primrec.const 0)).computablePred.of_eq
      fun _ ↦ by simp
  · rw [isIdeal_iff]
    refine ⟨Set.singleton_nonempty _, fun a ha b hb ↦ ?_, fun a ha b hba ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at ha hb ⊢
      rw [ha, hb, sup_bot_eq]
    · rw [Set.mem_singleton_iff] at ha ⊢
      exact le_bot_iff.1 (ha ▸ hba)
  · ext x
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    rw [← isZero_iff_cls_eq_bot, isZero_iff]
    constructor
    · rintro rfl y
      rw [le_iff]
      show (max 0 y = 0 ↔ y = 0)
      omega
    · intro h
      have h1 := (le_iff (twoElement n)).1 (h 0)
      change (max x 0 = 0 ↔ 0 = 0) at h1
      omega

end CSLibExtTest.Computability.Decidability.SigmaBooleanAlgebra
