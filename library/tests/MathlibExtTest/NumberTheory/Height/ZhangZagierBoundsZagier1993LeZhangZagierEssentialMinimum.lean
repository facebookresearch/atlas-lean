/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.ZhangZagierBoundsZagier1993LeZhangZagierEssentialMinimum

/-!
# Consequences of Zagier's lower bound

The symbolic lower bound implies strict positivity of the Zhang--Zagier essential minimum.

Source: Don Zagier, “Algebraic numbers close to both 0 and 1,” Math. Comp. 61 (1993),
no. 203, 485–491; also recorded in teorth/optimizationproblems, `constants/82a.md`.
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.Height
namespace ZhangZagierBoundsZagier1993LeZhangZagierEssentialMinimum

open MathlibExt.NumberTheory.Height

private theorem essentialMinimum_pos : 0 < zhangZagierEssentialMinimum := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hr : 1 < (1 + Real.sqrt 5) / 2 := by linarith
  have hpos : 0 < (1 / 2 : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) :=
    mul_pos (by norm_num) (Real.log_pos hr)
  exact hpos.trans_le zagier1993_le_zhangZagierEssentialMinimum

example : 0 < zhangZagierEssentialMinimum := essentialMinimum_pos

end ZhangZagierBoundsZagier1993LeZhangZagierEssentialMinimum
end MathlibExtTest.NumberTheory.Height
