/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzGoldenRatio
import Mathlib.Tactic.Linarith

open Real

-- Three is strictly larger than the threshold; no coprimality condition is imposed.
example : {z : ℤ × ℤ | 0 < z.2 ∧
    |goldenRatio - (z.1 : ℝ) / z.2| < 1 / (3 * (z.2 : ℝ) ^ 2)}.Finite :=
  finite_goldenRatio_approximants (by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)])
