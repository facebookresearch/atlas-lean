/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Strip

/-! # Reduction keeps a periodic function fixed -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

example {f : ℂ → ℝ} (h : Function.Periodic f 1) (z : ℂ) :
    ∃ t : ℂ, t.re ∈ Set.Icc (0 : ℝ) 1 ∧ t.im = z.im ∧ f t = f z :=
  ⟨_, (reduce_strip z).1, (reduce_strip z).2, periodic_shift h z _⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
