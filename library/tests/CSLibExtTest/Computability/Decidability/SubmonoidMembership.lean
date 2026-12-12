/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.SubmonoidMembership
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Int.Basic

/-! # Tests for uniform submonoid membership -/

open Cslib.Decidability Cslib.Decidability.SubmonoidMembership

-- The empty generator list still generates the identity, not every element of the monoid.
example : membership (MonoidHom.id (FreeMonoid Bool)) ([], []) ∧
    ¬ membership (MonoidHom.id (FreeMonoid Bool)) ([], [true]) := by
  constructor
  · exact (membership_iff_concat _ _ _).2 ⟨[], by simp⟩
  · intro h
    obtain ⟨words, hw, he⟩ := (membership_iff_concat _ _ _).1 h
    cases words with
    | nil => exact FreeMonoid.one_ne_of true he
    | cons x xs => simpa using hw x (List.mem_cons_self ..)

-- The input generator words can be used repeatedly and in an order different from the list.
example : membership (MonoidHom.id (FreeMonoid Bool)) ([[false], [true]], [true, false, true]) :=
  (membership_iff_concat _ _ _).2 ⟨[[true], [false], [true]], by simp⟩

private def intEval : FreeGroup (Fin 1) →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd 1)

-- Positive generator values do not allow the inverse, unless we explicitly adjoin inverse words.
example : ¬ membership (signedEvaluation intEval) ([[(0, true)]], [(0, false)]) := by
  intro h
  change signedEvaluation intEval (FreeMonoid.ofList [(0, false)]) ∈
    Submonoid.closure ((fun w ↦ signedEvaluation intEval (FreeMonoid.ofList w)) ''
      {w | w ∈ ([[(0, true)]] : List (List (Fin 1 × Bool)))}) at h
  simp only [signedEvaluation_ofList, List.mem_singleton, Set.ofPred_eq_eq_singleton,
    Set.image_singleton, FreeGroup.mk_eq_of, FreeGroup.mk_eq_inv_of, map_inv, intEval,
    FreeGroup.lift_apply_of, Submonoid.mem_closure_singleton] at h
  obtain ⟨k, hk⟩ := h
  have hk' := congrArg Multiplicative.toAdd hk
  simp only [toAdd_pow, toAdd_inv, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hk'
  omega

example : membership (signedEvaluation intEval)
    ([[(0, true)]] ++ ([[(0, true)]] : List (List (Fin 1 × Bool))).map FreeGroup.invRev,
      [(0, false)]) := by
  apply (membership_adjoin_inverses_iff _ _ _).2
  rw [FreeGroup.mk_eq_inv_of, map_inv]
  exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨[(0, true)], by simp, rfl⟩)

private def trivialEval (n : ℕ) : FreeMonoid (Fin n) →* PUnit.{1} := 1

private theorem trivialEval_surjective (n : ℕ) : Function.Surjective (trivialEval n) :=
  fun y ↦ ⟨1, Subsingleton.elim _ y⟩

-- Transfer the uniform decider to the empty alphabet, then hold the generators fixed.
example : TM2Decidable (fun w ↦ membership (trivialEval 0) ([], w)) := by
  have h : SubmonoidMembershipSolvable (trivialEval 1) := by
    refine tm2Decidable_iff_computablePred.mpr
      (ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true, ?_⟩)
    funext p
    exact propext ⟨fun _ ↦ rfl, fun _ ↦ by
      change _ ∈ Submonoid.closure _
      convert Submonoid.one_mem (_ : Submonoid PUnit.{1}) using 1⟩
  exact ((submonoidMembershipSolvable_iff (trivialEval_surjective 0)
    (trivialEval_surjective 1)).mpr h).fixed_generators []
