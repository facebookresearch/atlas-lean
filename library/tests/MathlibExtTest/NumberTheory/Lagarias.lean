/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.Lagarias

open MathlibExt.NumberTheory.Lagarias
open MathlibExt.NumberTheory.LagariasWanted.NumberTheory
open scoped ArithmeticFunction.sigma
open Real

example : (σ 1 1 : ℝ) = harmonic 1 + exp (harmonic 1 : ℝ) * log (harmonic 1 : ℝ) := by
  norm_num [show harmonic 1 = 1 by norm_num [harmonic_succ, harmonic]]

-- The central divisor of a square contributes only once.
example : (7 : ℝ) ≤ harmonic 4 + exp (harmonic 4 : ℝ) * log (harmonic 4 : ℝ) := by
  have h := small_bound (n := 4) (by decide) (by decide)
  simpa only [show σ 1 4 = 7 by decide, Nat.cast_ofNat] using h

example : (σ 1 5040 : ℝ) ≤ harmonic 5040 + exp (harmonic 5040 : ℝ) * log (harmonic 5040 : ℝ) :=
  small_bound (by decide) (by decide)

example (h : RiemannHypothesis) :
    (σ 1 5041 : ℝ) ≤ harmonic 5041 + exp (harmonic 5041 : ℝ) * log (harmonic 5041 : ℝ) :=
  riemann_hypothesis_iff_lagarias_elementary_criterion.mp h 5041 (by decide)

example (h : LagariasElementaryCriterion) : RiemannHypothesis :=
  riemann_hypothesis_iff_lagarias_elementary_criterion.mpr h
