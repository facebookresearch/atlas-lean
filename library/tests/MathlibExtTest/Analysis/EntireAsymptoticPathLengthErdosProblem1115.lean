/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.EntireAsymptoticPathLengthErdosProblem1115
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Consequences of the failure of a linear length bound

The same counterexample defeats every proposed constant and in particular
cannot tend to infinity along the positive real axis.
-/

open Filter MeasureTheory Set
open MathlibExt.Analysis.EntireAsymptoticPathLengthErdosProblem1115Wanted

private theorem counterexample :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ HasFiniteOrder f ∧ (∃ z w, f z ≠ f w) ∧
      ∀ γ : ℝ → ℂ, LipschitzWith 1 γ →
        Tendsto (fun t => ‖f (γ t)‖) atTop atTop →
        ∀ C : ℝ, ∃ r : ℝ, 1 ≤ r ∧
          ENNReal.ofReal (C * r) < volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} := by
  by_contra! h
  apply asymptoticPathOfLinearLength_refuted
  intro f hf ho hn
  obtain ⟨γ, hl, ht, C, hc⟩ := h f hf ho hn
  exact ⟨γ, hl, ht, C, hc⟩

example : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ HasFiniteOrder f ∧ (∃ z w, f z ≠ f w) ∧
    ¬ Tendsto (fun t : ℝ => ‖f t‖) atTop atTop := by
  obtain ⟨f, hf, ho, hn, h⟩ := counterexample
  refine ⟨f, hf, ho, hn, fun ht => ?_⟩
  obtain ⟨r, _, hr⟩ := h Complex.ofReal Complex.isometry_ofReal.lipschitzWith ht 1
  have sub : {t : ℝ | 0 ≤ t ∧ ‖(t : ℂ)‖ < r} ⊆ Icc 0 r := by
    rintro t ⟨ht, he⟩
    exact ⟨ht, le_of_lt (by simpa [abs_of_nonneg ht] using he)⟩
  apply hr.not_ge
  exact (measure_mono sub).trans (by simp)
