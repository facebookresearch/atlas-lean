/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliers
import Mathlib.Tactic.NormNum

/-!
# Tests for fixed points and multipliers of the logistic map

These tests apply
`MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted.fixedPoints_and_multipliers`
to parameters `1 / 2`, `5 / 2`, and `7 / 2`, testing the absence of a nonzero fixed point,
local asymptotic stability, and repulsion, as well as interval preservation and multipliers.

## References

R. M. May, “Simple mathematical models with very complicated dynamics”, Nature 261
(1976), p. 460, equations (3), (5), and (6); Y. Vorobets, Dynamical Systems and Chaos,
Lecture 3 (2014), “Classification of fixed points (continued)”,
https://people.tamu.edu/~yvorobets/MATH614-2014A/Lect1-03web.pdf.
-/

open Filter Topology
open MathlibExt.Dynamics.LogisticMapFixedPointsAndMultipliersWanted

namespace MathlibExtTest.Dynamics.LogisticMapFixedPointsAndMultipliers

example : Function.IsFixedPt (logisticMap (1 / 2)) 0 ∧
    HasDerivAt (logisticMap (1 / 2)) (1 / 2) 0 := by
  have h := fixedPoints_and_multipliers (1 / 2) (by norm_num) (by norm_num)
  exact ⟨h.2.1, h.2.2.1⟩

example : ¬ ∃ p ∈ Set.Icc (0 : ℝ) 1, p ≠ 0 ∧
    Function.IsFixedPt (logisticMap (1 / 2)) p := by
  intro hex
  have h := (fixedPoints_and_multipliers (1 / 2) (by norm_num) (by norm_num)).2.2.2.1.mp hex
  norm_num at h

example : logisticMap (5 / 2) (2 / 5) ∈ Set.Icc (0 : ℝ) 1 := by
  exact (fixedPoints_and_multipliers (5 / 2) (by norm_num) (by norm_num)).1 (by norm_num)

example : HasDerivAt (logisticMap (5 / 2)) (-1 / 2) (3 / 5) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - 3 / 5| < δ →
      ∀ n : ℕ, |(logisticMap (5 / 2))^[n] x - 3 / 5| < 1 / 10) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - 3 / 5| < δ →
      Tendsto (fun n : ℕ => (logisticMap (5 / 2))^[n] x) atTop (𝓝 (3 / 5))) := by
  have h := fixedPoints_and_multipliers (5 / 2) (by norm_num) (by norm_num)
  have hp := h.2.2.2.2 (3 / 5) (by norm_num) (by norm_num)
    (by norm_num [Function.IsFixedPt, logisticMap])
  have hs := hp.2.2.1 ⟨by norm_num, by norm_num⟩
  refine ⟨?_, hs.1 (1 / 10) (by norm_num), hs.2⟩
  convert hp.2.1 using 1
  norm_num

example : HasDerivAt (logisticMap (7 / 2)) (-3 / 2) (5 / 7) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ 5 / 7 → |x - 5 / 7| < δ →
      ∃ n : ℕ, δ ≤ |(logisticMap (7 / 2))^[n] x - 5 / 7| := by
  have h := fixedPoints_and_multipliers (7 / 2) (by norm_num) (by norm_num)
  have hp := h.2.2.2.2 (5 / 7) (by norm_num) (by norm_num)
    (by norm_num [Function.IsFixedPt, logisticMap])
  refine ⟨?_, hp.2.2.2 (by norm_num)⟩
  convert hp.2.1 using 1
  norm_num

end MathlibExtTest.Dynamics.LogisticMapFixedPointsAndMultipliers
