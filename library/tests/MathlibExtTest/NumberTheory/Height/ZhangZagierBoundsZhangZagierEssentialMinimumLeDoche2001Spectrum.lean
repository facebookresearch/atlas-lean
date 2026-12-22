/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumLeDoche2001Spectrum

/-! # Tests for Doche's Zhang–Zagier upper bound -/

namespace MathlibExtTest.NumberTheory.Height
namespace ZhangZagierBoundsZhangZagierEssentialMinimumLeDoche2001Spectrum

open MathlibExt.NumberTheory.Height

example : zhangZagierEssentialMinimum < (32 / 125 : ℝ) := by
  exact lt_of_le_of_lt zhangZagierEssentialMinimum_le_doche2001Spectrum (by norm_num)

end ZhangZagierBoundsZhangZagierEssentialMinimumLeDoche2001Spectrum
end MathlibExtTest.NumberTheory.Height
