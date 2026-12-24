/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.ContourIntegralExamples

open Complex

-- The arc `t ↦ t + t² i` of the parabola `y = x²` is a path from `0` to `1 + i` with the
-- parametrization that `curveIntegral_parabolicArc` asks for, so the theorem applies to it.
example :
    let γ : Path (0 : ℂ) (1 + I) :=
      ⟨⟨fun t => (t : ℂ) + (t : ℂ) ^ 2 * I, by fun_prop⟩, by simp, by simp⟩
    (∫ᶜ z in γ, (z.re ^ 2 + z.im + z.re * z.im * I : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
      4 / 15 + 5 / 4 * I := by
  intro γ
  obtain ⟨h₁, h₂⟩ := curveIntegral_parabolicArc γ fun _ => rfl
  exact h₁.trans h₂

-- Mathlib's segment from `0` to `1 + i` has the parametrization that
-- `curveIntegral_diagonalSegment` asks for.
example :
    (∫ᶜ z in Path.segment (0 : ℂ) (1 + I),
      (z.re ^ 2 + z.im + z.re * z.im * I : ℂ) • ContinuousLinearMap.id ℂ ℂ) =
      1 / 2 + 7 / 6 * I := by
  obtain ⟨h₁, h₂⟩ := curveIntegral_diagonalSegment (Path.segment (0 : ℂ) (1 + I)) fun t => by
    simp [Path.segment_apply, AffineMap.lineMap_apply]
    ring
  exact h₁.trans h₂

-- The two paths have the same endpoints, and the two integrals differ.
example : (4 / 15 + 5 / 4 * I : ℂ) ≠ 1 / 2 + 7 / 6 * I := by
  intro h
  have h' := congrArg Complex.re h
  norm_num at h'
