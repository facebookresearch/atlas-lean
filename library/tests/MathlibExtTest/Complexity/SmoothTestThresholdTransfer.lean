/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmoothTestThresholdTransfer
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X : Bool → ℝ) (Y : Fin 3 → ℝ) (u : ℝ)
    (h : ∀ (g : ℝ → ℝ) (M : ℝ), ContDiff ℝ 3 g → 0 ≤ M → (∀ x, |iteratedDeriv 3 g x| ≤ M) →
      (𝔼 a, g (X a)) = 𝔼 b, g (Y b)) :
    (𝔼 a, if X a ≤ u then (1:ℝ) else 0) ≤ 𝔼 b, if Y b ≤ u+1 then (1:ℝ) else 0 := by
  obtain ⟨C,_,transfer⟩ := smooth_test_threshold_transfer
  have bound := transfer X Y 0 le_rfl (fun g M sg mp hd => by rw [h g M sg mp hd]; norm_num) u 1 zero_lt_one
  simpa using bound.2.1
