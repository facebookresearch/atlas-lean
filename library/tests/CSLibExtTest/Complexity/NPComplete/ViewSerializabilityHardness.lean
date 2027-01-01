/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ViewSerializabilityHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to VIEW SERIALIZABILITY
-/

namespace CSLibExtTest.Complexity.NPComplete.ViewSerializabilityHardness

open MetaMathlibExt.Complexity.NPComplete.ViewSerializability
open Cslib.Complexity

-- The reduction makes the problem NP-hard.
example : NPHard viewSerializabilityDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_viewSerializability

-- The reduction sends the empty formula, which every assignment satisfies, to a view-serializable
-- instance, and a formula with an empty clause to an instance that is not view-serializable.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    viewSerializabilityDec (f (Cslib.CookLevin.encodeCNF [])) = true ∧
    viewSerializabilityDec (f (Cslib.CookLevin.encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_viewSerializability
  refine ⟨f, hf, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨_, hv⟩ := (DenseSAT.ToBinary.satDec_encodeCNF _).mp hs
    simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.ViewSerializabilityHardness
