/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RobinCriterion.LandauTail

/-! # A single entire interpolant suffices for the disk hypotheses -/

namespace MetaMathlibExt.Robin

example {f : ℝ → ℝ} (hf : Measurable f) (hp : ∀ x, 1 < x → 0 ≤ f x)
    (hi : ∀ y : ℝ, 1 < y → MeasureTheory.IntegrableOn (fun x => f x * x ^ (-y)) (Set.Ioi 1))
    {F : ℂ → ℂ} (hd : Differentiable ℂ F)
    (he : Set.EqOn F (tailMellin f) {s : ℂ | 0 < s.re}) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-(1 / 2 : ℝ))) (Set.Ioi 1) := by
  refine landau_tail hf hp (a := 0) hi ?_ (by norm_num)
  exact fun _ hc _ => ⟨1, F, zero_lt_one, hd.differentiableOn,
    fun _ hz => he (lt_trans hc.1 hz.2)⟩

end MetaMathlibExt.Robin
