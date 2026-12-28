/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.CoupledLogisticPredatorPrey
import Mathlib.Tactic.NormNum

open CoupledLogisticPredatorPrey

-- The origin and predator-free branch coincide at a = 1.
example : Function.IsFixedPt (step 1 2 3 4) (0, 0) := by norm_num [Function.IsFixedPt, step]

-- The corrected predator-free sink interval is nonempty; the printed minimum is negative here.
example : (∀ r ∈ spectrum ℝ (jacobian 2 (1 / 4) 1 1 (1 / 2) 0), |r| < 1) ∧
    min ((1 : ℝ) / 2 - 1 - 1) (1 / 2 + 1 - 1) < 0 := by
  refine ⟨?_, by norm_num⟩
  convert (predatorFree_sink_iff (a := 2) (b := 1 / 4) (d := 1)
    (by norm_num) (by norm_num) (by norm_num) 1).2 (by norm_num) using 1
  norm_num

-- Both the collision and the other, strictly subunit, multiplier at a prey-free threshold.
example : coexistence 2 2 2 1 = (0, 1 / 2) ∧
    (∀ r : ℝ, r ∈ spectrum ℝ (jacobian 2 2 2 1 0 (1 / 2)) ↔ r = 1 ∨ r = 0) := by
  refine ⟨by norm_num [coexistence], fun r => ?_⟩
  convert spectrum_preyFree (b := 2) (by norm_num) 2 2 1 r using 1 <;> norm_num

-- The same multiplier has slope −1, stays in the coexistence spectrum near the collision,
-- and crosses from above 1 to below 1 as a increases through 2.
open Filter Topology in
example : ∃ e : ℝ → ℝ, e 2 = 1 ∧ HasDerivAt e (-1) 2 ∧
    ∀ᶠ a in 𝓝 (2 : ℝ),
      e a ∈ spectrum ℝ (jacobian a 2 2 1 (coexistence a 2 2 1).1 (coexistence a 2 2 1).2) ∧
      0 < e a ∧ (e a < 1 ↔ 2 < a) ∧ (1 < e a ↔ a < 2) := by
  have ht : ((2 : ℝ) * 2 + 2 - 2) / 2 = 2 := by norm_num
  simpa only [ht] using (preyFree_transcritical (b := 2) (c := 2) (d := 1)
    (by norm_num) (by norm_num) (by norm_num)).2

-- At these positive parameters the two terms in the last display of the proof of Theorem 10
-- agree: the spectral threshold holds, but its cubic nondegeneracy test gives zero.
example : let a : ℝ := 7 / 2
    let b : ℝ := 3 / 2
    let c : ℝ := 27 / 2
    let d : ℝ := 7 / 2
    a = (b * c - b - c) / b ∧ 2 - b = 1 / 2 ∧
    2 * b ^ 2 * ((b + d - 3) * a + d) ^ 2 -
      2 * d * b ^ 2 * (a + 1) * ((b + d - 3) * a - d) / (b - 1) = 0 := by
  norm_num

-- With growth rates 3 and 4, only the second coordinate axis has a true two-cycle.
example : let F := step 3 4 1 1
    (¬ ∃ x : ℝ, F (F (x, 0)) = (x, 0) ∧ F (x, 0) ≠ (x, 0)) ∧
    ∃ y : ℝ, F (F (0, y)) = (0, y) ∧ F (0, y) ≠ (0, y) := by
  obtain ⟨hx, hy⟩ := axial_twoCycle_iff (a := 3) (b := 4) (by norm_num) (by norm_num) 1 1
  exact ⟨fun h => (lt_irrefl _) (hx.mp h), hy.mpr (by norm_num)⟩
