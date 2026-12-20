/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ParallelMachinesDeadlinesHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The reduction has the direction needed to transfer NP-hardness without assuming membership.
example : Cslib.Complexity.NPHard parallelMachinesDeadlinesDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_parallelMachinesDeadlines

-- The same polynomial-time map distinguishes an empty conjunction from an empty clause
-- and rejects a bit string missing even the length prefix.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    parallelMachinesDeadlinesDec (f (encodeCNF [])) = true ∧
    parallelMachinesDeadlinesDec (f (encodeCNF [[]])) = false ∧
    parallelMachinesDeadlinesDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_parallelMachinesDeadlines
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.ParallelMachinesDeadlines
