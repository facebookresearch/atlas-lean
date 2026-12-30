/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.TaylorTail

/-! # The second derivative of a convergent tail transform -/

namespace MetaMathlibExt.Robin

example {f : ℝ → ℝ} (hf : Measurable f) {a b : ℝ} (h : HasTailIntegral f a b)
    {s : ℂ} (hs : a < s.re) :
    iteratedDeriv 2 (tailMellin f) s = tailMellin (fun x => f x * Real.log x ^ 2) s := by
  simpa only [neg_sq] using tailMellin_iteratedDeriv hf h.1 2 hs

end MetaMathlibExt.Robin
