/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to the unit robot flow shop with release dates

The reduction accepts a satisfiable formula, rejects an unsatisfiable one and a string that
encodes no formula, and gives NP-completeness together with membership in NP.
-/

open Cslib.Complexity Cslib.CookLevin
open DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopUnitReleaseTotalCompletion

example : NPComplete robotFlowShopUnitReleaseTotalCompletionDec :=
  .mk robotFlowShopUnitReleaseTotalCompletion_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_robotFlowShopUnitReleaseTotalCompletion)

-- The formula `x₀ ∧ (¬x₀ ∨ x₁)`.
private def satisfiable : CNF := [[(0, true)], [(0, false), (1, true)]]

-- The formula `x₀ ∧ (¬x₀ ∨ x₁) ∧ ¬x₁`.
private def unsatisfiable : CNF := satisfiable ++ [[(1, false)]]

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    robotFlowShopUnitReleaseTotalCompletionDec (f (encodeCNF satisfiable)) = true ∧
    robotFlowShopUnitReleaseTotalCompletionDec (f (encodeCNF unsatisfiable)) = false ∧
    robotFlowShopUnitReleaseTotalCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_robotFlowShopUnitReleaseTotalCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← correct]
  · rw [satDec_encodeCNF]
    exact ⟨fun _ => true, by simp [satisfiable]⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp only [unsatisfiable, satisfiable, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Prod.mk.injEq] at hv
    obtain ⟨⟨_, _, ⟨rfl, rfl⟩, h₀⟩, ⟨_, _, h, h₁⟩, ⟨_, _, ⟨rfl, rfl⟩, h₂⟩⟩ := hv
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  · exact satDec_of_decodeCNF_eq_none rfl
