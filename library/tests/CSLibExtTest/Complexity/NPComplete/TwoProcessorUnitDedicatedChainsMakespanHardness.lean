/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanTwoProcessorUnitDedicatedChainsMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to `P2|chains;p_i=1;fix_i|C_max`

With membership in NP the reduction gives NP-completeness, and its outputs include both a
yes-instance and a no-instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanHardness

open Cslib.Complexity Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespan

example : NPComplete twoProcessorUnitDedicatedChainsMakespanDec :=
  ⟨twoProcessorUnitDedicatedChainsMakespan_mem_NP, NPHard.of_polyManyOneRed
    CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_twoProcessorUnitDedicatedChainsMakespan⟩

-- The formula without clauses is satisfiable, and an empty clause makes a formula unsatisfiable.
-- A bit string that encodes no formula also goes to a no-instance.
example : ∃ f, IsPolyTime f ∧
    twoProcessorUnitDedicatedChainsMakespanDec (f (encodeCNF [])) = true ∧
    twoProcessorUnitDedicatedChainsMakespanDec (f (encodeCNF [[]])) = false ∧
    twoProcessorUnitDedicatedChainsMakespanDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorUnitDedicatedChainsMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (DenseSAT.ToBinary.satDec_encodeCNF []).2 ⟨fun _ => false, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsMakespanHardness
