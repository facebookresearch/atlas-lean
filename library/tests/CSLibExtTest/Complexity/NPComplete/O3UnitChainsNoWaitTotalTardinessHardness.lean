/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to no-wait open-shop total tardiness
-/

namespace CSLibExtTest.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness

-- One and the same reduction handles an empty conjunction, an empty clause and malformed input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    o3UnitChainsNoWaitTotalTardinessDec (f (encodeCNF [])) = true ∧
    o3UnitChainsNoWaitTotalTardinessDec (f (encodeCNF [[]])) = false ∧
    o3UnitChainsNoWaitTotalTardinessDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_o3UnitChainsNoWaitTotalTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨_, hs⟩ := (satDec_encodeCNF _).mp hsat
    obtain ⟨_, _, hm, _⟩ := hs [] (by simp)
    contradiction
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessHardness
