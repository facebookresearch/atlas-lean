/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.DiskContinuation

/-! # Tests of continuation across the critical strip -/

namespace MetaMathlibExt.Robin

example (h : AnalyticOnNhd ℂ errorTransform {s | 1 / 2 < s.re})
    {z : ℂ} (hz : riemannZeta₁ z = 0) : z.re ≤ 1 / 2 :=
  le_of_not_gt fun h' => nonzero_of_analytic h h' hz

example : riemannZeta₁ 2 ≠ 0 := by
  apply nonzero_of_analytic (c := 1) _ (by norm_num)
  exact fun s hs => analytic_errorTransform
    (analytic_tail measurable_cutError (fun _ => integrable_cutError) s hs)

end MetaMathlibExt.Robin
