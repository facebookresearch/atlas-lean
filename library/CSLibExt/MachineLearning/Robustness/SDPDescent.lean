/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

public section

open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.Robustness

/-- **One-step contraction at step size 1/20.** In real Euclidean space of dimension
$d\ge 1$, let $D=\|x-\mu\|_2>0$. Suppose $19D/20\le s\le 5D/4$ and $g$ is a unit vector
with $\langle g,\mu-x\rangle\ge D/15$. Then the update $x^+=x+(s/20)g$ satisfies
$\|x^+-\mu\|_2^2\le (1-1/500)D^2$. The dimension bound records the setting of the
estimate and is unnecessary for the norm calculation.

Source: Y. Cherapanamjeri, N. Flammarion, and P. L. Bartlett,
[Fast Mean Estimation with Sub-Gaussian Rates](https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf),
Proceedings of the 32nd Conference on Learning Theory (COLT 2019), PMLR 99, 786–806,
Appendix G, proof of Theorem 1, Case 1 (not read; unverified). -/
theorem sdpDescent_step_contraction {d : ℕ} (_hd : 1 ≤ d)
    (x μ g : EuclideanSpace ℝ (Fin d)) (s : ℝ) (hD : 0 < ‖x - μ‖)
    (hlower : 19 * ‖x - μ‖ / 20 ≤ s) (hupper : s ≤ 5 * ‖x - μ‖ / 4)
    (hg : ‖g‖ = 1) (halign : ‖x - μ‖ / 15 ≤ ⟪g, μ - x⟫) :
    ‖x + (s / 20) • g - μ‖ ^ 2 ≤ (1 - 1 / 500) * ‖x - μ‖ ^ 2 := by
  have hs : 0 ≤ s := by linarith
  have hstep : 0 ≤ s / 20 := by linarith
  rw [show x + (s / 20) • g - μ = (s / 20) • g - (μ - x) by abel,
    norm_sub_sq_real, norm_smul_of_nonneg hstep, hg, real_inner_smul_left, norm_sub_rev μ x]
  linarith only [mul_le_mul_of_nonneg_left halign hs, mul_le_mul_of_nonneg_left hupper hs,
    mul_le_mul_of_nonneg_right hlower hD.le, sq_nonneg ‖x - μ‖]

end Cslib.MachineLearning.Robustness
