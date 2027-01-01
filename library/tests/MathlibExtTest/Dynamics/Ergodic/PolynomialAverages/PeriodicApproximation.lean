/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.PeriodicApproximation

import Mathlib.Tactic

/-! Averages of the powers of a linear isometry along polynomial sequences. -/

@[expose] public section

namespace MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.PeriodicApproximation

open Filter Topology
open MathlibExt.Dynamics.PolynomialAverages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- The averages of `U ^ (n ^ 2) v` tend to zero when `v` is orthogonal to all periodic vectors.
example (U : H ≃ₗᵢ[ℝ] H) (v : H)
    (hv : ∀ q : ℤ, q ≠ 0 → ∀ w, (U ^ q) w = w → inner ℝ v w = 0) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ • ∑ n ∈ Finset.range M, (U ^ ((n : ℤ) ^ 2)) v) atTop (𝓝 0) := by
  refine tendsto_average_zero_of_orthogonal_periodic
    (V := fun k : ℤ => (U ^ k).toLinearIsometry) (fun j k x => ?_) (fun x => ?_) hv 2
    (fun n => (n : ℤ) ^ 2) ?_ ?_
  · simp [zpow_add]
  · simp
  · intro h k n
    simp only [fwdDiff]
    push_cast
    ring
  · intro h
    have := h 1
    norm_num at this

-- Every power of an isometry fixes the vectors fixed by the isometry.
example (U : H ≃ₗᵢ[ℝ] H) (w : H) (hw : U w = w) (b : ℤ) : (U ^ b) w = w := by
  have := fixed_mul_of_action (V := fun k : ℤ => (U ^ k).toLinearIsometry)
    (fun j k x => by simp [zpow_add]) (fun x => by simp) (a := 1) (w := w) (by simpa using hw) b
  simpa using this

end MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.PeriodicApproximation
