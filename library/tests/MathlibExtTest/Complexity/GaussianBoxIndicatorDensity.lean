/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianBoxIndicatorDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Set

example (n : ℕ) :
    let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    let sides := insert (Set.univ : Set ℝ) (Set.range Set.Iic)
    let boxes := Set.pi Set.univ '' (Set.pi Set.univ (fun _ : Fin n => sides))
    let V := {v : Lp ℝ 1 μ | ∃ (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) (a : ℝ),
      s∈boxes ∧ v=indicatorConstLp 1 hs (measure_ne_top μ s) a}
    (Submodule.span ℝ V).topologicalClosure=⊤ := by
  exact gaussian_box_indicator_density n _
