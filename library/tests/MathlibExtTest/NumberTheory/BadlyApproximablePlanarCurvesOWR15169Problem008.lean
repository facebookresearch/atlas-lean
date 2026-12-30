/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import MathlibExt.NumberTheory.BadlyApproximablePlanarCurvesOWR15169Problem008

/-! # The parabola in Davenport's problem -/

namespace MathlibExtTest.NumberTheory.BadlyApproximablePlanarCurvesOWR15169Problem008

open MathlibExt.NumberTheory.BadlyApproximablePlanarCurvesOWR15169Problem008Wanted

example :
    ¬ Set.Countable {p ∈ badSet (1 / 3) (2 / 3) |
    ∃ x ∈ Set.Ioo (0 : ℝ) 2, p = (x, x ^ 2)} := by
  have hsmooth : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := contDiff_id.pow 2
  refine davenportProblemPlanarCurves_holds (fun x ↦ x ^ 2) 0 2 (by norm_num)
    hsmooth.contDiffOn ⟨1, by norm_num, ?_⟩ (1 / 3) (2 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num [iteratedDeriv_pow, Nat.descFactorial]

example :
    ¬ Set.Countable {p ∈ badSet (2 / 3) (1 / 3) |
    ∃ x ∈ Set.Ioo (0 : ℝ) 2, p = (x, -(x ^ 2))} := by
  let f := fun x : ℝ ↦ x ^ 2
  have hsmooth : ContDiff ℝ 2 (-f) := (contDiff_id.pow 2 : ContDiff ℝ 2 f).neg
  refine davenportProblemPlanarCurves_holds (-f) 0 2 (by norm_num)
    hsmooth.contDiffOn ⟨1, by norm_num, ?_⟩ (2 / 3) (1 / 3) (by norm_num) (by norm_num)
    (by norm_num)
  rw [iteratedDeriv_neg]
  norm_num [f, iteratedDeriv_pow, Nat.descFactorial]

example : ((1 : ℝ), (1 : ℝ)) ∉ badSet (1 / 3) (2 / 3) := by
  rintro ⟨c, hc, h⟩
  have h₁ := h 1 Nat.one_pos
  norm_num [MetaMathlibExt.distToNearestInt, Real.zero_rpow] at h₁
  exact hc.not_gt h₁

end MathlibExtTest.NumberTheory.BadlyApproximablePlanarCurvesOWR15169Problem008
