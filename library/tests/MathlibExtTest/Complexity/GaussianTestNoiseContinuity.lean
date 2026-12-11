/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianTestNoiseContinuity
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory in
example (f : EuclideanSpace ℝ (Fin 3) → ℝ) (h : Integrable f (stdGaussian _)) :=
  gaussian_test_noise_continuity f h
