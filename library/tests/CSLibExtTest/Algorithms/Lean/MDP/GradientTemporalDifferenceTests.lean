/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.GradientTemporalDifference

/-!
# Tests for expected gradient temporal-difference updates

The two-state example with `γ = 9/10`: `A θ = -4/5 θ`, `Aᵀ w = -4/5 w`, `C w = w`, `b = r 0`. The
gradient temporal-difference step is the affine map with the block matrix
`[[1, -4α/5], [4α/5, 1 - α]]`. With `r = 0`, `α = 1/2` and the start `(1, 0)`, one gradient step
gives `(1, 2/5)`, while one temporal-difference step moves `1` away from `θ* = 0`, to `7/5`.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.GradientTemporalDifference

-- `A θ = -4/5 θ` for `γ = 9/10`.
example (r : Fin 2 → ℝ) (θ : ℝ) :
    tdOp twoStateKernel (9 / 10) twoStateFeatures twoStateLaw θ = -4 / 5 * θ := by
  rw [(td_diverges_gtd_converges (γ := 9 / 10) (by norm_num) r).1]
  ring

-- The gradient temporal-difference step and its block matrix.
example (r : Fin 2 → ℝ) (α θ w : ℝ) :
    gtdStep twoStateKernel (9 / 10) twoStateFeatures twoStateLaw r α (θ, w) =
      (θ + α * (-4 / 5) * w, w + α * (r 0 + 4 / 5 * θ - w)) := by
  simp [gtdStep, tdOp, tdOpAdj, featureCov, tdTarget, tdDir, twoStateKernel, twoStateFeatures,
    twoStateLaw, Fin.sum_univ_two, RCLike.inner_apply]
  exact ⟨by ring, Or.inl (by ring)⟩

-- One gradient step from `(1, 0)` with `r = 0` and `α = 1/2`.
example : gtdStep twoStateKernel (9 / 10) twoStateFeatures twoStateLaw 0 (1 / 2) (1, 0) =
    (1, 2 / 5) := by
  simp [gtdStep, tdOp, tdOpAdj, featureCov, tdTarget, tdDir, twoStateKernel, twoStateFeatures,
    twoStateLaw, Fin.sum_univ_two, RCLike.inner_apply]
  norm_num

-- One temporal-difference step from `1` moves away from `θ* = 0`.
example : tdExpectedStep twoStateKernel (9 / 10) twoStateFeatures twoStateLaw 0 (1 / 2) 1 =
    7 / 5 := by
  simp [tdExpectedStep, tdOp, tdTarget, tdDir, twoStateKernel, twoStateFeatures, twoStateLaw,
    Fin.sum_univ_two, RCLike.inner_apply]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.GradientTemporalDifference
