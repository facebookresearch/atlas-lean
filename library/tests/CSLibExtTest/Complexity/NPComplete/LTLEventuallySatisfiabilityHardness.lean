/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityHardness
import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityLtlEventuallySatisfiabilityMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to LTL(F) satisfiability
-/

namespace MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability

open Cslib.Complexity Cslib.CookLevin DenseSAT.ToBinary

-- The same map handles the empty conjunction, two distinct names with opposite polarities,
-- an empty clause, contradictory units, and a truncated clause count.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ltlEventuallySatisfiabilityDec (f (encodeCNF [])) = true ∧
    ltlEventuallySatisfiabilityDec (f (encodeCNF [[(0, true)], [(256, false)]])) = true ∧
    ltlEventuallySatisfiabilityDec (f (encodeCNF [[]])) = false ∧
    ltlEventuallySatisfiabilityDec (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    ltlEventuallySatisfiabilityDec (f [true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_ltlEventuallySatisfiability
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun n => decide (n = 0), by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

example : NPComplete ltlEventuallySatisfiabilityDec :=
  NPComplete.mk ltlEventuallySatisfiability_mem_NP
    (NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_ltlEventuallySatisfiability)

end MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability
