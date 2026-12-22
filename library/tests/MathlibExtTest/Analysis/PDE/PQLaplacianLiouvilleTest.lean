/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import MathlibExt.Analysis.PDE.PQLaplacianLiouville

/-!
# Tests for the Liouville theorem for the `(p, q)` Laplacian

The positive example supplies every hypothesis at `m = q - 1`. The standalone example
checks the weak inequality at `m = 0` by testing a positive constant against a bump.
-/

open MeasureTheory

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

-- Every positive constant satisfies the hypotheses for (p, q, s, m) = (3, 2, 1/2, 1).
private theorem positive_constant (c : ℝ) (hc : 0 < c) :
    ∃ d : ℝ, ∀ x : Space3, (fun _ : Space3 => c) x = d := by
  refine EuclideanSpace.eq_const_of_pqLaplacian_supersolution 3 3 2 (1 / 2) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ => c) contDiff_const (fun _ => hc) ?_
  intro φ _ _ _
  simp

-- Standalone example: at m = 0, u ≡ 1 has zero flux and a strictly positive source test.
private theorem zero_gradient_exponent :
    ¬ (∀ φ : Space3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        (∫ x, ((fun _ : Space3 => (1 : ℝ)) x) ^ (1 / 2 : ℝ) *
          ‖gradient (fun _ : Space3 => (1 : ℝ)) x‖ ^ (0 : ℝ) * φ x) ≤
          (∫ x, inner ℝ (‖gradient (fun _ : Space3 => (1 : ℝ)) x‖ ^ (3 - 2 : ℝ) •
            gradient (fun _ : Space3 => (1 : ℝ)) x) (gradient φ x)) +
          (∫ x, inner ℝ (‖gradient (fun _ : Space3 => (1 : ℝ)) x‖ ^ (2 - 2 : ℝ) •
            gradient (fun _ : Space3 => (1 : ℝ)) x) (gradient φ x))) := by
  intro hweak
  let b : ContDiffBump (0 : Space3) := ⟨1, 2, by norm_num, by norm_num⟩
  have hsupport := b.hasCompactSupport
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hpos : 0 < ∫ x : Space3, b x :=
    integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Space3)) b.continuous
      (b.continuous.integrable_of_hasCompactSupport hsupport) b.nonneg' (by simp [hb0])
  have hle : (∫ x : Space3, b x) ≤ 0 := by
    simpa using hweak b b.contDiff hsupport b.nonneg'
  exact (not_lt_of_ge hle) hpos
