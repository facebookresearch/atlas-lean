/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.BoundaryContinuation

/-! # Test of the continuation at one -/

namespace MetaMathlibExt.Robin

example : ∃ U : ℂ → ℂ, AnalyticAt ℂ U 1 ∧
    ∀ᶠ z in nhds (1 : ℂ), 1 < z.re → U z = tailMellin cutError z := by
  have h : AnalyticOnNhd ℂ errorTransform {s | 1 < s.re} := fun s hs =>
    analytic_errorTransform (analytic_tail measurable_cutError (fun _ => integrable_cutError) s hs)
  simpa using continue_cutError one_pos le_rfl h

end MetaMathlibExt.Robin
