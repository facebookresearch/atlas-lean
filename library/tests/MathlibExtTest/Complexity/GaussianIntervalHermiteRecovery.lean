/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianIntervalHermiteRecovery
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Polynomial

example (a b c : ℝ) (ab : a < b) (ac : a < c)
    (eq : ∀ k : Fin 4,
      (∫ x in a..b, aeval x (hermite (k.val+1)) * gaussianPDFReal 0 1 x) =
        ∫ x in a..c, aeval x (hermite (k.val+1)) * gaussianPDFReal 0 1 x) : b = c := by
  exact (((gaussian_interval_hermite_recovery a b ab).2.2.2 a c ac).mp
    (fun k => (eq k).symm)).2.symm
