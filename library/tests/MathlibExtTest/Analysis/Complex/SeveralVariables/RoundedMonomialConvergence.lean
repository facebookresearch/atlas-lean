/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.RoundedMonomialConvergence

/-!
# Tests for pointwise convergence of rounded monomials
-/

open MathlibExt.SeveralComplexVariables Filter Topology

-- A zero coordinate of positive weight kills all terms after the first.
example : Summable (fun k : ℕ => ‖(0 : ℂ) ^ ⌈(k : ℝ) * (1 / 2)⌉₊‖) := by
  have h := roundedMonomial_convergence (n := 1) (fun _ => 1 / 2)
    (fun _ => by positivity) 0 (fun _ => 0)
  simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using h.1

-- On the boundary even oscillating terms prevent convergence of ordinary partial sums.
example : ¬ ∃ s : ℂ, Tendsto (fun N => ∑ k ∈ Finset.range N, (-1 : ℂ) ^ k) atTop (𝓝 s) := by
  have h := roundedMonomial_convergence (n := 1) (fun _ => 1) (fun _ => zero_le_one)
    0 (fun _ => -1)
  simpa using h.2 (by simp)

-- With zero weight, the zero coordinate contributes one, not zero.
example : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
  have h := roundedMonomial_convergence (n := 1) (fun _ => 0) (fun _ => le_rfl) 0 (fun _ => 0)
  simpa using h.1
