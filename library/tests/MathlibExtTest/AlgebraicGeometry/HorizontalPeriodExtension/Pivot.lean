/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension.Pivot

/-! # A single component needs no denominator change -/

namespace MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension

local notation "P₀" => nhdsWithin (0 : ℂ) {0}ᶜ

example : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ t in P₀, g t = 1 := by
  obtain ⟨b, g, dg, hg⟩ := analytic_pivot (a := ()) (m := 0)
    (f := fun _ _ => (1 : ℂ)) (Filter.Eventually.of_forall fun _ => rfl)
    (fun _ => Filter.Eventually.of_forall fun _ => differentiableAt_const _)
    (Filter.Eventually.of_forall fun _ _ => by simp)
  exact ⟨g b, dg b, hg.mono fun _ h => (h.2 b).trans (by simp)⟩

end MathlibExt.AlgebraicGeometry.HorizontalPeriodExtension
