/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ARZIMM

/-! # Checks for the zero-inflated autoregressive count kernel -/

namespace Domains.Biology.Omics.ARZIMM.Tests

open MeasureTheory Real

private noncomputable def pair : Parameters 2 where
  interaction := Matrix.of fun m j => if m = 0 ∧ j = 1 then 1 else 0
  zeroLogit := fun _ => 0
  offset := fun m => if m = 0 then log 2 else 0

-- Only the second lagged count affects the first mean, and the offset doubles it.
example (y : Fin 2 → ℕ) : (pair.mean y 0 : ℝ) = ((y 1 : ℝ) + 1) * 2 := by
  rw [Parameters.coe_mean, exp_add]
  simp [pair, exp_log (show (0 : ℝ) < y 1 + 1 by positivity), exp_log (by norm_num : (0 : ℝ) < 2)]

example (y : Fin 2 → ℕ) : (pair.mean y 1 : ℝ) = 1 := by
  simp [Parameters.coe_mean, pair]

-- Each of the two structural probabilities is one half.
example (y : Fin 2 → ℕ) : 1 / 4 ≤ (pair.transition y).real {0} := by
  apply le_trans _ (pair.prod_zeroProb_le_transition_zero y)
  norm_num [Fin.prod_univ_two, Parameters.coe_zeroProb, pair, sigmoid_zero]

example (P : Parameters 0) (y z : Fin 0 → ℕ) : (P.transition y).real {z} = 1 := by
  simp [P.transition_real_singleton]

end Domains.Biology.Omics.ARZIMM.Tests
