/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumFillIn
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to MINIMUM FILL-IN
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumFillIn

open MetaMathlibExt.Complexity.NPComplete.MinimumFillIn
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- One map must distinguish an empty conjunction, an empty clause and a decoding failure.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    minimumFillInDec (f (encodeCNF [])) = true ∧
    minimumFillInDec (f (encodeCNF [[]])) = false ∧ minimumFillInDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_minimumFillIn
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h]
    apply Bool.eq_false_iff.mpr
    intro hsat
    obtain ⟨_, hs⟩ := (satDec_encodeCNF _).mp hsat
    simpa using hs [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.MinimumFillIn
