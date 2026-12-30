/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The relaxed triangle inequality for the squared Euclidean norm

For vectors `u`, `v` of a Euclidean space and every real `a > 0`,
`‖u + v‖ ^ 2 ≤ (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2`.

## Main results

* `EuclideanSpace.norm_add_sq_le_one_add_mul_add_one_add_inv_mul`
-/

public section

/-- **Relaxed triangle inequality for the squared Euclidean norm.** For every natural number $d$
(for $d = 0$ both sides are $0$), all vectors $u, v \in \mathbb{R}^d$ and every real $a > 0$, the
Euclidean norm satisfies
$\|u + v\|_2^2 \le (1 + a) \|u\|_2^2 + (1 + a^{-1}) \|v\|_2^2$.

Source: [S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich and A. T. Suresh, *SCAFFOLD:
Stochastic Controlled Averaging for Federated Learning* (supplement, Appendix B.2,
Lemma 3(1))][karimireddy2020scaffold]; also [arXiv:1910.06378v4 (PDF p. 16,
Lemma 3(1))][karimireddy2021scaffoldv4]. -/
theorem EuclideanSpace.norm_add_sq_le_one_add_mul_add_one_add_inv_mul {d : ℕ} {a : ℝ} (ha : 0 < a)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ‖u + v‖ ^ 2 ≤ (1 + a) * ‖u‖ ^ 2 + (1 + a⁻¹) * ‖v‖ ^ 2 := by
  have hinner : inner ℝ u v ≤ ‖u‖ * ‖v‖ := (Real.le_norm_self _).trans (norm_inner_le_norm u v)
  have hsq : 0 ≤ a⁻¹ * (a * ‖u‖ - ‖v‖) ^ 2 := by positivity
  have hexpand : a⁻¹ * (a * ‖u‖ - ‖v‖) ^ 2 =
      a * ‖u‖ ^ 2 - 2 * (‖u‖ * ‖v‖) + a⁻¹ * ‖v‖ ^ 2 := by
    field_simp
    ring
  rw [norm_add_sq_real]
  linarith
