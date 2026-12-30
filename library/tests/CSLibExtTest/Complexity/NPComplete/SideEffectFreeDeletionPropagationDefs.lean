/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagationMemNP

namespace CSLibExtTest.Complexity.NPComplete.SideEffectFreeDeletionPropagationDefs

open MetaMathlibExt.Complexity.NPComplete.SideEffectFreeDeletionPropagation
open MetaMathlibExt.BitstringEncoding

-- Two distinct join witnesses give one projected tuple.
private def twoPaths : SideEffectFreeDeletionPropagationInstance :=
  ([(1, 2), (1, 3)], [(2, 4), (3, 4)], (1, 4))

example : view (rel₁ twoPaths) (rel₂ twoPaths) = {target twoPaths} := by decide

example : WellFormed twoPaths := by unfold WellFormed; decide

example : ¬ WellFormed ([(1, 2)], [(3, 4)], (1, 4)) := by unfold WellFormed; decide

example : ¬ WellFormed ([(1, 2), (1, 2)], [(2, 4)], (1, 4)) := by
  simp [WellFormed]

example : sideEffectFreeDeletionPropagationDec (bitEncode twoPaths) = true := by
  simp only [sideEffectFreeDeletionPropagationDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, rel₁ twoPaths, Finset.Subset.refl _, ∅,
    Finset.empty_subset _, by decide⟩

end CSLibExtTest.Complexity.NPComplete.SideEffectFreeDeletionPropagationDefs
