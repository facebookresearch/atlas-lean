/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SignConsistentConvexGxE
import Mathlib.Tactic.NormNum

open MeasureTheory StatisticalGenetics

-- A deterministic residual is a common residual law, including a nonzero location shift.
example (φ : ℝ → ℝ) (s x : ℝ) : residualMean (Measure.dirac s) φ x = φ (x + s) := by
  simp [residualMean]

-- With a common point-mass residual, the balanced binary design with unit loadings has
-- positive main and interaction coefficients after exponentiation (unlike the counterexample).
example : let F := residualMean (Measure.dirac (0 : ℝ)) (fun x : ℝ => (2 : ℝ) ^ x)
    (F 1 - F (-1)) / 2 = 3 / 4 ∧ F 1 - F 0 - F 0 + F (-1) = 1 / 2 := by
  norm_num [residualMean, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

-- Equal second moments of the residual do not make its law the same across cells:
-- in an off-diagonal cell it is zero with probability 3/4, but never in a diagonal cell.
example : homoskedasticCellMean (fun y => if y = 0 then 1 else 0) false true = 3 / 4 ∧
    homoskedasticCellMean (fun y => if y = -1 then 1 else 0) false false = 0 := by
  norm_num [homoskedasticCellMean]
