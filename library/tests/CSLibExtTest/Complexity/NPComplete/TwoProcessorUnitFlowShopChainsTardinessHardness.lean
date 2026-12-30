/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the hardness of two-processor unit-time flow-shop total tardiness with chains

The reduction from SAT gives NP-hardness and, with membership in NP, NP-completeness. It also
preserves the decision on a satisfiable formula, on an unsatisfiable one and on a bit string that
encodes no formula.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessHardness

open Cslib.Complexity Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness

private theorem hard : NPHard twoProcessorUnitFlowShopChainsTardinessDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_twoProcessorUnitFlowShopChainsTardiness

example : NPComplete twoProcessorUnitFlowShopChainsTardinessDec :=
  .mk twoProcessorUnitFlowShopChainsTardiness_mem_NP hard

-- The formula `x₁ ∧ (¬ x₁ ∨ x₂)`, the formula `x₁ ∧ ¬ x₁`, and a truncated code.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    twoProcessorUnitFlowShopChainsTardinessDec
      (f (encodeCNF [[(1, true)], [(1, false), (2, true)]])) = true ∧
    twoProcessorUnitFlowShopChainsTardinessDec
      (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    twoProcessorUnitFlowShopChainsTardinessDec (f [true, false, true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorUnitFlowShopChainsTardiness
  refine ⟨f, hf, ?_, ?_, (h _).symm.trans (satDec_of_decodeCNF_eq_none (by decide))⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessHardness
