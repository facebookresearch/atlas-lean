/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosMinimumOverlapConstantLowerBoundW2022Holds

/-! Tests of White's lower bound and of a witnessing translation for each admissible pair
and each threshold `q < 379005 / 1000000`. -/

namespace MathlibExtTest.NumberTheory.ErdosMinimumOverlapConstantLowerBoundW2022Holds

open MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

example : (379005 : ℝ) / 1000000 ≤ C₁ᵦ := lowerBound_W2022_holds

example {f g : ℝ → ℝ} (h : ContinuousAdmissible f g) {q : ℝ}
    (hq : q < 379005 / 1000000) :
    ∃ t ∈ continuousTranslationInterval, q < continuousOverlap f g t := by
  have hscore := (hq.trans_le lowerBound_W2022_holds).trans_le
    (continuousMinimumOverlapConstant_isUniversalLowerBound f g h)
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup (continuousOverlapValues_nonempty f g) hscore
  exact ⟨t, ht, hlt⟩

end MathlibExtTest.NumberTheory.ErdosMinimumOverlapConstantLowerBoundW2022Holds
