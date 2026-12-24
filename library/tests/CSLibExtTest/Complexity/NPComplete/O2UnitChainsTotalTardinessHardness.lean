/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O2UnitChainsTotalTardinessHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the SAT reduction to two-machine open shop with total tardiness
-/

namespace CSLibExtTest.Complexity.NPComplete.O2UnitChainsTotalTardinessHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.O2UnitChainsTotalTardiness

-- One reduction must handle the empty formula, an empty clause, and an invalid encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    o2UnitChainsTotalTardinessDec (f (encodeCNF [])) = true ∧
    o2UnitChainsTotalTardinessDec (f (encodeCNF [[]])) = false ∧
    o2UnitChainsTotalTardinessDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_o2UnitChainsTotalTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hsat
    obtain ⟨_, hv⟩ := (satDec_encodeCNF _).mp hsat
    obtain ⟨_, _, he, _⟩ := hv [] (by simp)
    exact List.not_mem_nil he
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.O2UnitChainsTotalTardinessHardness
