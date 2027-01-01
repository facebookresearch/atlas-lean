/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BeardwoodHaltonHammersleyStripTour

/-!
# Tests for Steinerberger's upper bound
-/

namespace MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted

example : β₂ ≤ (92117 : ℝ) / 100000 - (9 : ℝ) / 16 * (1 / 1000000) :=
  steinerberger2015ImprovedUpperBound_holds

example : β₂ ∈ Set.Ico (5 / 8 : ℝ) (92117 / 100000) := by
  have h : β₂ ≤ _ := steinerberger2015ImprovedUpperBound_holds
  exact ⟨bhh1959LowerBound_holds, h.trans_lt (by norm_num)⟩

end MathlibExt.Probability.BeardwoodHaltonHammersleyConstantWanted
