/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceConvolutionBound

/-!
# Absolute convergence for a logarithmic coefficient
-/

open MathlibExt.Combinatorics.PrimeWalk Filter Real

example : ∀ᶠ X : ℝ in atTop, Summable
    (twistTerm (1 + step X) (-1) (fun n => log n)) := by
  filter_upwards [summable_controlled] with X h
  exact h le_rfl (fun n => Or.inr (abs_of_nonneg (log_natCast_nonneg n)).le) (by simp)
