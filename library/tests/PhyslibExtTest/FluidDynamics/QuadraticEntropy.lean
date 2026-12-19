/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.FluidDynamics.QuadraticEntropy

/-!
# Tests for quadratic entropy across a scalar shock

## i. Equal entropy on both sides

The Burgers states `-1` and `1` have the same quadratic entropy and flux, so the front
is stationary. The entropy flux still jumps and distinguishes the two directions.
-/

open ScalarShock

namespace PhyslibExtTest.FluidDynamics.QuadraticEntropy

example {φ φt φx : ℝ → ℝ → ℝ} (h : IsPositiveTimeTest φ φt φx) :
    weakResidual burgersFlux (movingStep (-1) 1 0) φt φx = 0 ∧
    entropyAction burgersEntropy burgersEntropyFlux (movingStep (-1) 1 0) φt φx =
      2 / 3 * ∫ t in Set.Ioi 0, φ t 0 := by
  have hd : deriv burgersFlux = id := funext fun v => (burgers_entropyPair.1 v).deriv
  have hF : ContDiff ℝ 2 burgersFlux := by unfold burgersFlux; fun_prop
  have hpos : ∀ v, 0 < deriv (deriv burgersFlux) v := by simp [hd]
  have hq : ∀ v, HasDerivAt burgersEntropyFlux (v * deriv burgersFlux v) v := by
    rw [hd]
    exact burgers_entropyPair.2.2.1
  have H := (quadraticEntropyDefect_movingStep hF hpos hq
    (show (-1 : ℝ) ≠ 1 by norm_num)).1 _ _ _ h
  norm_num [burgersFlux, burgersEntropyFlux] at H ⊢
  exact H

example {φ φt φx : ℝ → ℝ → ℝ} (h : IsPositiveTimeTest φ φt φx)
    (hn : ∀ t x, 0 ≤ φ t x) :
    entropyAction burgersEntropy burgersEntropyFlux (movingStep 1 (-1) 0) φt φx ≤ 0 := by
  rw [entropyAction_movingStep _ _ _ _ _ h]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num [burgersEntropyFlux])
    (MeasureTheory.integral_nonneg fun t => hn t _)

end PhyslibExtTest.FluidDynamics.QuadraticEntropy
