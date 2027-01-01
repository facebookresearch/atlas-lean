/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.RationalCoefficients
import Mathlib.Tactic.NormNum

/-! # Avoidance for integer progressions -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (u : ℝ) : ∃ r : ℤ, u + r * (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  step_hits_unit (by constructor <;> norm_num) u

example (a : ℝ) (ha : Irrational a) (b c : ℝ) :
    ∃ r n : ℤ, -(r + (a * n ^ 2 + b * n + c)) ∈ Set.Ioo (0 : ℝ) 1 := by
  by_contra! h
  obtain ⟨d, p, _, hd, he, -⟩ := rational_quadratic (a := a) (b := b) (c := c)
    (neg_ne_zero.mpr one_ne_zero) (by simpa using h)
  exact (ha.intCast_mul hd).ne_int p he

end MathlibExt.Dynamics.IndefiniteValues
