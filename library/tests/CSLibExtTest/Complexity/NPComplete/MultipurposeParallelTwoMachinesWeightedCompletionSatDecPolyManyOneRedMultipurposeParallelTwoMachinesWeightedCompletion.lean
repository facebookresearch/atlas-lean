/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletionSatDecPolyManyOneRedMultipurposeParallelTwoMachinesWeightedCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to two-machine multipurpose scheduling

One reduction accepts a satisfiable CNF encoding, rejects a contradictory CNF encoding,
and rejects malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion

private def satisfiable : CNF := [[(0, true)], [(0, false), (1, true)]]
private def contradictory : CNF := [[(0, true)], [(0, false)]]

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multipurposeParallelTwoMachinesWeightedCompletionDec (f (encodeCNF satisfiable)) = true ∧
    multipurposeParallelTwoMachinesWeightedCompletionDec (f (encodeCNF contradictory)) = false ∧
    (∀ x, decodeCNF x = none →
      multipurposeParallelTwoMachinesWeightedCompletionDec (f x) = false) := by
  obtain ⟨f, htime, hdecision⟩ :=
    satDec_polyManyOneRed_multipurposeParallelTwoMachinesWeightedCompletion
  refine ⟨f, htime, ?_, ?_, fun x hx => (hdecision x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← hdecision, satDec_encodeCNF]
    refine ⟨fun _ => true, fun C hC => ?_⟩
    rcases List.mem_cons.mp hC with rfl | hC
    · exact ⟨0, true, by decide, rfl⟩
    · obtain rfl := List.mem_singleton.mp hC
      exact ⟨1, true, by decide, rfl⟩
  · rw [← hdecision, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨x, b, hpos, htrue⟩ := hv [(0, true)] (by simp [contradictory])
    obtain ⟨y, c, hneg, hfalse⟩ := hv [(0, false)] (by simp [contradictory])
    simp only [List.mem_singleton, Prod.mk.injEq] at hpos hneg
    rcases hpos with ⟨rfl, rfl⟩
    rcases hneg with ⟨rfl, rfl⟩
    exact Bool.noConfusion (htrue.symm.trans hfalse)

end CSLibExtTest.Complexity.NPComplete.MultipurposeParallelTwoMachinesWeightedCompletion
