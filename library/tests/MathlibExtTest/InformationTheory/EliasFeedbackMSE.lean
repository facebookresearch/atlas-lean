/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.EliasFeedbackMSE

open InformationTheory Real
open scoped InnerProductSpace

-- Equal signal and noise energy halves the residual energy at each round.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r z : ℕ → E) (h : r 0 ≠ 0)
    (hz : ∀ n, ‖z n‖^2 = 1) (ho : ∀ n, ⟪r n,z n⟫_ℝ = 0)
    (step : ∀ n, r (n+1) = r n - (‖r n‖/2) • ((1/‖r n‖) • r n + z n)) (n : ℕ) :
    ‖r n‖^2 = ‖r 0‖^2*(1/2:ℝ)^n := by
  have H := elias_feedback_mse r z 1 1 (by norm_num) (by norm_num) h hz ho
  norm_num at H
  exact (H (by simpa [one_div] using step) n).1
