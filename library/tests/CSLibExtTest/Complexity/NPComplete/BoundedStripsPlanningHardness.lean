/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningHardness
import CSLibExt.Complexity.NPComplete.BoundedStripsPlanningMemNP
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete

/-!
# Tests for the reduction to bounded STRIPS planning
-/

open Cslib.Complexity Cslib.Complexity.Karp Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.BoundedStripsPlanning

-- The two halves use the same decision problem and the canonical reduction relation.
example : NPComplete boundedStripsPlanningDec :=
  NPComplete.mk boundedStripsPlanning_mem_NP
    (NPHard.of_polyManyOneRed sat3Dec_npHard sat3Dec_polyManyOneRed_boundedStripsPlanning)

-- A single reduction distinguishes an empty formula, a formula with an empty clause,
-- an overlong (but satisfiable) clause and a malformed bit string.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    boundedStripsPlanningDec (f (encodeCNF [])) = true ∧
    boundedStripsPlanningDec (f (encodeCNF [[]])) = false ∧
    boundedStripsPlanningDec (f (encodeCNF [[(0, true), (1, true), (2, true), (3, true)]])) =
      false ∧ boundedStripsPlanningDec (f []) = false := by
  classical
  obtain ⟨f, hf, h⟩ := sat3Dec_polyManyOneRed_boundedStripsPlanning
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, sat3Dec, decide_eq_true_eq]
    exact ⟨[], rfl, rfl, fun _ => false, by simp⟩
  · rw [← h, sat3Dec, decide_eq_false_iff_not]
    rintro ⟨φ, he, _, v, hv⟩
    obtain rfl := encodeCNF_injective he
    simpa using hv [] List.mem_cons_self
  · rw [← h, sat3Dec, decide_eq_false_iff_not]
    rintro ⟨φ, he, h3, _⟩
    obtain rfl := encodeCNF_injective he
    contradiction
  · rw [← h, sat3Dec, decide_eq_false_iff_not]
    exact fun ⟨φ, he, _⟩ => encodeCNF_ne_nil φ he
