/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.PrimePhase

open Filter MathlibExt.NumberTheory.PrimeClosure
open scoped Topology

example (θ : ℝ) (hθ : ∀ h : ℕ, 0 < h → ∀ m : ℤ, θ * h ≠ m) :
    Tendsto (fun N : ℕ => primeSum N θ / N) atTop (𝓝 0) := by
  have h : Minor atTop id (fun _ : ℕ => θ) := by
    intro h hh
    have hp : 0 < ‖((θ * h : ℝ) : UnitAddCircle)‖ := by
      rw [UnitAddCircle.norm_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr (hθ h hh _))
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hp
  exact h.prime tendsto_id
