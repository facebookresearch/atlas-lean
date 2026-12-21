/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Sequential.SubExponentialBoundary
import Mathlib.Tactic

open MeasureTheory MathlibExt.Probability.Statistics

-- A concrete filtered probability space, scale 2, positive tilt and 5% one-sided risk.
example : IsSubExponentialBoundary (Measure.dirac ())
    (⊥ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) 2 (1 / 20)
    (fun v => (Real.log 20 + empiricalBernsteinPsi 2 (1 / 4) * v) / (1 / 4)) := by
  have h := isSubExponentialBoundary_linear (μ := Measure.dirac ())
    (ℱ := (⊥ : Filtration ℕ (inferInstance : MeasurableSpace Unit)))
    (c := 2) (l := 1 / 4) (α := 1 / 20) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h
