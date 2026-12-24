/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProductPanelRatioShift
import Mathlib.Tactic

/-! # Inclusion stability in a fixed-quota product panel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Foundations and Trends in Theoretical Computer Science* 7(1–3), published December 2012 version,
§2.3, Algorithm 2.24, p. 24. Vadhan samples independent uniform oracle locations. This comparison of
inclusion changes in fixed-size weighted panels is local. -/

namespace ProductPanelRatioShiftTest
open MathlibExt.Probability.ProductPanelRatioShift

example := shift (I := Fin 3) (k := 2)
  ![(3 : ℝ), 2, 1] ![(1 : ℝ), 2, 3] (by intro i; fin_cases i <;> norm_num)
  (by intro i; fin_cases i <;> norm_num) 0 {1, 2}
  (by intro i; fin_cases i <;> norm_num) (2 / 3) (by norm_num) (by
    intro i hi; fin_cases i
    · norm_num at hi
    · norm_num
    · norm_num)

example : weight ![(3 : ℝ), 2, 1] {0, 1} = 6 := by
  simp [weight]; norm_num

end ProductPanelRatioShiftTest
