/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PowerAlphabetEntropy
import MathlibExt.InformationTheory.HammingBallVolume

open Real InformationTheory

namespace MathlibExtTest.InformationTheory.PowerAlphabetEntropy

-- A genuinely nonintegral exponent at the closed right endpoint of the ternary range.
example :
    ((2 / 3) * log ((3 : ℝ) ^ (5 / 2 : ℝ) - 1) + binEntropy (2 / 3)) /
      log ((3 : ℝ) ^ (5 / 2 : ℝ)) ≤ qaryEntropy 3 (2 / 3) / log 3 := by
  exact normalized_qaryEntropy_rpow_le (q := 3) (m := 5 / 2) (ρ := 2 / 3)
    (by decide) (by norm_num) (by norm_num) (by norm_num)

-- At an integral exponent both sides agree with the ordinary normalized q-ary entropies.
example {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2 / 3) :
    qaryEntropy 9 p / log 9 ≤ qaryEntropy 3 p / log 3 := by
  have h := normalized_qaryEntropy_rpow_le (q := 3) (m := 2) (ρ := p)
    (by decide) le_rfl hp (by norm_num; linarith)
  norm_num at h
  rw [MathlibExt.InformationTheory.HammingBallVolume.qaryEntropy_eq]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def] at h
  convert h using 2
  norm_num
  ring

end MathlibExtTest.InformationTheory.PowerAlphabetEntropy
