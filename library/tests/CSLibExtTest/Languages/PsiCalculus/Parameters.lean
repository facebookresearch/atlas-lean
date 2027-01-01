/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.PsiCalculus.Parameters
import Mathlib.Basic.Countable.Basic

/-! The same pairs of bits serve as terms, conditions and assertions.
Only the first bit is observable by entailment. -/

open Cslib.Nominal Cslib.PsiCalculus

private instance boolAction : MulAction (FinPerm ℕ) Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance boolNominal : NominalSet ℕ Bool where
  finiteSupport _ := ⟨∅, fun _ _ ↦ rfl⟩

private def bits : NominalDatatype ℕ (Bool × Bool) where
  Symbol := Empty
  arity _ := Empty
  op i := nomatch i

-- All supports are empty, so substitution can ignore the replacements.
private def substBits : bits.Substitution bits where
  subst x _ _ := x
  equivariant _ _ _ _ := rfl
  supp_subset _ _ y _ i := by
    rw [supp_eq_empty_of_equivariant (Atom := ℕ) (x := y i) (fun _ ↦ rfl)]
    exact Finset.empty_subset _
  rename _ _ _ _ _ _ := rfl

private def params : Parameters bits bits bits where
  termSubst := substBits
  conditionSubst := substBits
  assertionSubst := substBits
  channel := ⟨fun _ ↦ (false, false), fun _ _ ↦ rfl⟩
  compose := ⟨fun (p, q) ↦ (xor p.1 q.1, p.2), fun _ _ ↦ rfl⟩
  unit := (false, false)
  unit_fixed _ _ := rfl
  entails p u := p.1 = u.1
  entails_swap _ _ _ _ := Iff.rfl

private theorem observed (p q : Bool × Bool) : params.assertionSetoid p q ↔ p.1 = q.1 := by
  rw [Parameters.assertionSetoid_iff]
  change (∀ u : Bool × Bool, p.1 = u.1 ↔ q.1 = u.1) ↔ _
  exact ⟨fun h ↦ (h q).mpr rfl, fun h u ↦ by rw [h]⟩

private theorem valid : params.IsValid where
  channel_symm _ _ _ h := h
  channel_trans _ _ _ _ h _ := h
  compose_left _ _ r h :=
    (observed _ _).mpr (congrArg (fun b ↦ xor b r.1) ((observed _ _).mp h))
  compose_assoc p q r := (observed _ _).mpr (Bool.xor_assoc p.1 q.1 r.1)
  compose_comm p q := (observed _ _).mpr (Bool.xor_comm p.1 q.1)
  unit_compose p := (observed _ _).mpr (Bool.false_xor p.1)
  compose_unit p := (observed _ _).mpr (Bool.xor_false p.1)

-- Raw composition can retain different second bits when its arguments are exchanged.
example : params.compose ((true, false), (true, true)) ≠
    params.compose ((true, true), (true, false)) := by decide

example : letI _assertionClasses := valid.assertionMonoid
    Quotient.mk params.assertionSetoid (true, false) *
      Quotient.mk params.assertionSetoid (true, true) = 1 := by
  rw [valid.mul_mk]
  exact Quotient.sound ((observed _ _).mpr rfl)

-- Validity allows a nonreflexive channel relation, failure of weakening,
-- and a class whose square differs from itself.
example : ¬ params.entails (true, false) (params.channel (params.unit, params.unit)) := by
  simp [params]

example : params.entails params.unit params.unit ∧
    ¬ params.entails (params.compose (params.unit, (true, false))) params.unit := by
  exact ⟨rfl, by change ¬ true = false; decide⟩

example : ¬ params.assertionSetoid (params.compose ((true, false), (true, false)))
    (true, false) := by
  rw [observed]
  decide
