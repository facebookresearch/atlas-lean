/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LurothDiophantineApproximationDimHLurothWellApproximableSetRpowOfOneLe
import Mathlib.Tactic.NormNum

/-!
# Lüroth power-approximation dimension at exponent two

The dimension theorem yields dimension one third for the exponent-two approximation set.
-/

namespace MathlibExtTest.NumberTheory.LurothDiophantineApproximationDimHLurothWellApproximableSetRpowOfOneLe

open MeasureTheory

example : dimH (MetaMathlibExt.lurothWellApproximableSet
    (fun q => ((q : ℝ) ^ (2 : ℝ))⁻¹)) = ENNReal.ofReal (1 / 3 : ℝ) := by
  simpa only [show 1 + (2 : ℝ) = 3 by norm_num] using
    MetaMathlibExt.dimH_lurothWellApproximableSet_rpow_of_one_le 2 (by norm_num)

end MathlibExtTest.NumberTheory.LurothDiophantineApproximationDimHLurothWellApproximableSetRpowOfOneLe
