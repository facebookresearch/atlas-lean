/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKindReal

namespace MetaMathlibExt

example : modifiedBesselIReal 0 ⟨1, by norm_num⟩ = modifiedBesselI_zero 1 := by
  simpa [modifiedBesselI_zero] using modifiedBesselIReal_natCast 0 ⟨1, by norm_num⟩

example : modifiedBesselIReal 3 ⟨1 / 2, by norm_num⟩ = modifiedBesselI 3 (1 / 2) := by
  simpa using modifiedBesselIReal_natCast 3 ⟨1 / 2, by norm_num⟩

example : modifiedBesselIReal (1 / 2) ⟨2, by norm_num⟩ =
    ∑' k : ℕ, 1 / (k.factorial * Real.Gamma (k + 1 / 2 + 1)) := by
  norm_num [modifiedBesselIReal]

end MetaMathlibExt
