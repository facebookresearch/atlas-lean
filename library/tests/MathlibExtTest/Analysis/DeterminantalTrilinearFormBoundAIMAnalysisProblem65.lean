/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.DeterminantalTrilinearFormBoundAIMAnalysisProblem65

open MathlibExt.Analysis.DeterminantalTrilinearFormBoundAIMAnalysisProblem65Wanted
open MeasureTheory

example : det3 !₂[1, 0] !₂[0, 1] !₂[-1, -1] = 3 := by
  norm_num [det3, Matrix.det_fin_three]

example (f g : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ) (ε : ℝ) :
    truncatedDeterminantalForm f g 0 ε = 0 := by
  simp [truncatedDeterminantalForm]

example : ∃ K : ℝ, ∀ f g h : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ, ∃ L : ℂ,
    Filter.Tendsto (truncatedDeterminantalForm f g h) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) ∧
    ‖L‖ ≤ K * (eLpNorm f 3 volume).toReal * (eLpNorm g 3 volume).toReal *
      (eLpNorm h 3 volume).toReal := by
  simpa using determinantalTrilinearBound_holds 3 3 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
