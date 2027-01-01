/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Reduction
import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsHardness
import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Tests for the reduction to CLICKOMANIA with two colors and two columns

The reduction with membership in NP gives NP-completeness, and it keeps the answer on a
satisfiable formula, an unsatisfiable one and a bit string that is no formula. Two boards of the
construction are checked on their own: the one for the items `11, 11` and the prefix sums `11, 22`
can be cleared, and the one for the items `5, 15` and the prefix sums `10, 20` cannot.
-/

open Cslib.CookLevin Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.Clickomania
open MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns

example : NPComplete clickomaniaTwoColorsTwoColumnsDec :=
  ⟨clickomaniaTwoColorsTwoColumns_mem_NP,
    NPHard.of_polyManyOneRed SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_clickomaniaTwoColorsTwoColumns⟩

-- The same map accepts the empty formula but rejects an empty clause and a truncated code.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    clickomaniaTwoColorsTwoColumnsDec (f (encodeCNF [])) = true ∧
    clickomaniaTwoColorsTwoColumnsDec (f (encodeCNF [[]])) = false ∧
    clickomaniaTwoColorsTwoColumnsDec (f [true, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_clickomaniaTwoColorsTwoColumns
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, ha⟩
    have hnone := ha [] (by simp)
    simp at hnone
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

-- The board for two equal items can be cleared.
example : ClickomaniaFeasible (Internal.board [11, 11] 11 2) :=
  Internal.complete (by omega) (by decide) (by decide)
    ⟨fun i => i, by decide, by decide⟩

-- The board for the items `5, 15` cannot: neither item alone is `10`.
example : ¬ ClickomaniaFeasible (Internal.board [5, 15] 10 2) := fun h => by
  obtain ⟨g, -, hs⟩ := Internal.sound (M := 5) (by omega) (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) h
  have h1 := hs 1 (by omega)
  rw [Finset.sum_filter] at h1
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    List.getD_cons_zero, List.getD_cons_succ] at h1
  split_ifs at h1 <;> omega

-- A board is a full rectangle.
example : (Internal.board [1] 1 1).map List.length = [318, 318] := by decide +kernel
