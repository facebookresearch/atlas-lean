/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BalancedBicliqueSatDecPolyManyOneRedBalancedBiclique

/-!
# Testing the SAT reduction to BALANCED BICLIQUE

One polynomial-time map handles a satisfiable formula, contradictory units and a
truncated unary header.
-/

open Cslib.CookLevin
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.BalancedBiclique

private theorem accepts (x : List Bool) :
    satDec x = true ↔ ∃ φ, decodeCNF x = some φ ∧ CNFSat φ := by
  have h : satDec x = true ↔ x ∈ SATLang := by
    by_cases hx : x ∈ SATLang <;> simp [satDec, hx]
  rw [h]
  change IsSATEncoded x ↔ _
  unfold IsSATEncoded
  exact exists_congr fun φ => and_congr_left' (eq_comm.trans (decodeCNF_eq_some_iff x φ).symm)

example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    balancedBicliqueDec (f (encodeCNF [[(2, true), (3, false)], [(3, true)]])) = true ∧
    balancedBicliqueDec (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
    balancedBicliqueDec (f [true, true]) = false := by
  obtain ⟨f, hf, eq⟩ := satDec_polyManyOneRed_balancedBiclique
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← eq, accepts]
    exact ⟨_, decodeCNF_encodeCNF _, fun _ => true, by simp⟩
  · rw [← eq, ← Bool.not_eq_true, accepts]
    simp [decodeCNF_encodeCNF, CNFSat]
  · rw [← eq, ← Bool.not_eq_true, accepts, show decodeCNF [true, true] = none by rfl]
    simp
