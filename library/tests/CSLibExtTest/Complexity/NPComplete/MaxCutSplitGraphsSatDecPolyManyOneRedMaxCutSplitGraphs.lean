/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaxCutSplitGraphsSatDecPolyManyOneRedMaxCutSplitGraphs
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# SAT to MAX CUT on split graphs

As in `CSLibExtTest.Complexity.NPComplete.BBalancedCut`, test a single reduction on the empty
conjunction, a formula with an empty clause, and a malformed bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxCutSplitGraphs

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MaxCutSplitGraphs

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    maxCutSplitGraphsDec (f (encodeCNF [])) = true ∧
    maxCutSplitGraphsDec (f (encodeCNF [[]])) = false ∧
    maxCutSplitGraphsDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_maxCutSplitGraphs
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  exact ⟨⟨fun _ => false, by simp⟩, by simp [CNFSat], satDec_of_decodeCNF_eq_none (by decide)⟩

end CSLibExtTest.Complexity.NPComplete.MaxCutSplitGraphs
