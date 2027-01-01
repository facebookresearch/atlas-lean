/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespanHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespanMultiprocessorTaskFlowShopTreeReleaseMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to the MPT flow shop with tree precedence and release dates
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan

open BitstringEncoding Cslib.Complexity Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

-- Membership in NP and the reduction concern the same decision problem.
example : NPComplete multiprocessorTaskFlowShopTreeReleaseMakespanDec :=
  .mk multiprocessorTaskFlowShopTreeReleaseMakespan_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_multiprocessorTaskFlowShopTreeReleaseMakespan)

-- One reduction accepts a satisfiable formula and rejects a contradiction and a bit string that
-- encodes no formula.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multiprocessorTaskFlowShopTreeReleaseMakespanDec (f (encodeCNF [[(0, true)]])) = true ∧
    multiprocessorTaskFlowShopTreeReleaseMakespanDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    multiprocessorTaskFlowShopTreeReleaseMakespanDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiprocessorTaskFlowShopTreeReleaseMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => true, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · exact satDec_of_decodeCNF_eq_none rfl

-- With the lateness bound `-1`, the due dates `4` and `2` give the deadlines `3` and `1`, hence the
-- horizon `4`. The stages and the arc are reversed.
example : mirror (2, [[0], [0, 1]], [([1, 1], (4, 0)), ([1, 1], (3, 1))], [(0, 1)], (1, 2)) =
    (2, [[0, 1], [0]], [([1, 1], 1), ([1, 1], 3)], [(1, 0)], 4) := rfl

-- A job with a negative deadline is released at the horizon, too late to be completed by it.
example : mirror (1, [[0]], [([1], (2, 0)), ([1], (0, 5))], [], (0, 0)) =
    (1, [[0]], [([1], 0), ([1], 2)], [], 2) := rfl

-- The maximum-lateness problem rejects an empty job list, and so does the reduced instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    multiprocessorTaskFlowShopTreeReleaseMakespanDec
      (f (bitEncode ((1, [[0]], [], [], (0, 0)) : Source))) = false := by
  obtain ⟨f, hf, h⟩ := lateness_polyManyOneRed
  refine ⟨f, hf, ?_⟩
  rw [← h]
  simp [MultiprocessorTaskFlowShopTreeLateness.multiprocessorTaskFlowShopTreeLatenessDec,
    MultiprocessorTaskFlowShopTreeLateness.WellFormed]

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeReleaseMakespan
