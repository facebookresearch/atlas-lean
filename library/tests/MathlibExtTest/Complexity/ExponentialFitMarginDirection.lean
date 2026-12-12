/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ExponentialFitMarginDirection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open scoped InnerProductSpace

example {d : ℕ} (z : Fin 1 → EuclideanSpace ℝ (Fin d))
    (sep : ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 ∧ ∀ i, 0 < ⟪z i, u⟫_ℝ) :
    ∃ w : EuclideanSpace ℝ (Fin d),∀ u, ‖u‖≤1 →
      Real.exp (-⟪z 0,u⟫_ℝ)≤Real.exp (-⟪z 0,w⟫_ℝ) → u=w := by
  obtain ⟨w,_,_,_,all⟩ := exponential_fit_margin_direction z sep
  refine ⟨w,?_⟩; intro u hu e
  have h := (all 1 zero_lt_one).2 u (by simpa using hu) (by simpa using e)
  have d0 : ‖u-w‖^2≤0 := by simpa using h.2
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [d0,sq_nonneg ‖u-w‖]))
