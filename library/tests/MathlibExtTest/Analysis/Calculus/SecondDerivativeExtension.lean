/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SecondDerivativeExtension

open Set Real
open scoped NNReal

-- The slope bound may be zero: affine data still admit a global extension.
example : ∃ g : ℝ → ℝ, EqOn g id (Ioo (-2) 3) ∧ ContDiff ℝ 1 g ∧ LipschitzWith 0 (deriv g) := by
  apply exists_contDiff_extension_lipschitz_deriv (by norm_num) differentiableOn_id
  · simp [differentiableOn_const]
  · simp

-- One obtains a genuine one-sided derivative at zero without assuming an endpoint value of f.
example {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioo 0 1))
    (hd : DifferentiableOn ℝ (deriv f) (Ioo 0 1))
    (hb : ∃ K : ℝ≥0, ∀ x ∈ Ioo 0 1, ‖deriv (deriv f) x‖₊ ≤ K) :
    ∃ g : ℝ → ℝ, EqOn g f (Ioo 0 1) ∧ ∃ d, HasDerivWithinAt g d (Ico 0 1) 0 := by
  obtain ⟨g, heq, hg⟩ := exists_differentiable_extension_of_bounded_second_deriv hf hd hb
  exact ⟨g, heq, _, (hg 0 (by simp)).hasDerivWithinAt⟩

-- Boundedness does not suffice for differentiability of the relative derivative at that endpoint.
example : ¬ ∀ g : ℝ → ℝ, DifferentiableOn ℝ g (Ico 0 1) →
    DifferentiableOn ℝ (deriv g) (Ioo 0 1) →
    (∃ K : ℝ≥0, ∀ x ∈ Ioo 0 1, ‖deriv (deriv g) x‖₊ ≤ K) →
    DifferentiableWithinAt ℝ (derivWithin g (Ico 0 1)) (Ico 0 1) 0 := by
  intro h
  obtain ⟨g, hg, hd, hb, hno⟩ := exists_bounded_second_deriv_no_second_deriv_at_zero
  exact hno (h g hg hd hb)
