/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SubsetProductMemNP

/-!
# Tests for SUBSET PRODUCT membership in NP

The payloads `[false]` and `[false, false]` decode to `2` and `4`. Selecting both copies of `2`
works when the skipped middle entry is positive, but a zero there invalidates the whole instance.
-/

namespace CSLibExtTest.Complexity.NPComplete.SubsetProductMemNP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.SubsetProduct

private def input (n : ℕ) : List Bool :=
  delimit (delimit [false] ++ delimit (bitEncode n) ++ delimit [false]) ++ [false, false]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (input 7).length ∧ R (input 7, w)) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval (input 0).length ∧ R (input 0, w) := by
  obtain ⟨p, R, hR, h⟩ := subsetProduct_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, mt (h _).mpr ?_⟩
  · have hd : bitDecode (α := SubsetProductInstance) (input 7) = some ([2, 7, 2], 4) := by decide
    simp only [subsetProductDec, hd, decide_eq_true_eq]
    exact ⟨by unfold WellFormed; decide, [2, 2], by decide, rfl⟩
  · have hd : bitDecode (α := SubsetProductInstance) (input 0) = some ([2, 0, 2], 4) := by decide
    simp [subsetProductDec, hd, WellFormed]

end CSLibExtTest.Complexity.NPComplete.SubsetProductMemNP
