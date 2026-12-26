/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ErdosProblem1125
import Mathlib.Tactic.IntervalCases

namespace MathlibExt.Analysis.ErdosProblem1125Wanted

/-- The statement is proved and available under its name. -/
example : conjecture := conjecture_holds

end MathlibExt.Analysis.ErdosProblem1125Wanted

namespace MathlibExt.Analysis.ErdosProblem1125

/-- The function `i ↦ -i` satisfies the defining inequality of `IsF 1` vacuously: no `i` and
`h > 0` have `i + 2 * h ≤ 1`. -/
example : IsF 1 (fun i : ℕ => -(i : ℝ)) := by
  intro i h hh hle
  exfalso
  omega

/-- It does not satisfy `IsF 2`: for `i = 0` and `h = 1` the inequality reads `0 ≤ -3`. -/
example : ¬ IsF 2 (fun i : ℕ => -(i : ℝ)) := by
  intro hF
  have h := hF 0 1 one_pos (by norm_num)
  norm_num at h

/-- A step of size one puts `0` in `H^(2)` for `H = {1, 2}`. -/
example : (0 : ℝ) ∈ HSetPowSet 2 ({1, 2} : Set ℝ) := by
  change HSetPow 2 ({1, 2} : Set ℝ) 0
  refine HSetPow.step 1 one_pos ?_
  intro i hi₁ hi₂
  apply HSetPow.base
  interval_cases i <;> norm_num

end MathlibExt.Analysis.ErdosProblem1125
