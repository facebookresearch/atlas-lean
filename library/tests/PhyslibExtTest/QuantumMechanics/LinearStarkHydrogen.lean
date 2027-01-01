/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.LinearStarkHydrogen

/-!
# Tests for the linear Stark effect in the `n = 2` manifold of hydrogen

* Atomic units (`a₀ = 1`): `⟨2,0,0|z|2,1,0⟩ = -3`, and a selection-rule zero.
* A concrete field: for `e = 1`, `ℰ = 2` and `a₀ = 1`, the secular matrix has eigenvalue `6` on
  `(1, -1, 0, 0)/√2`.
* No field (`ℰ = 0`): the secular matrix is zero.
* The hypothesis `0 < a₀` matters: for `a₀ = -1` the factor `1/√(a₀³)` is `0`, the states vanish
  and `⟨2,0,0|z|2,1,0⟩ = 0`, not `-3 a₀ = 3`.
* Values of the states: `|2,1,m⟩` vanishes at the origin.
-/

@[expose] public section

open Real Matrix PhyslibExt.QuantumMechanics.LinearStarkHydrogen

namespace PhyslibExtTest.QuantumMechanics.LinearStarkHydrogen

/-- In atomic units, `⟨2,0,0|z|2,1,0⟩ = -3`. -/
example : zMatrixElement 1 0 1 = -3 := by
  have h := (linear_stark_effect_n2 one_pos 1 1).1 0 1
  simpa using h

/-- A matrix element between states of different `m` vanishes. -/
example {a₀ : ℝ} (ha₀ : 0 < a₀) : zMatrixElement a₀ 2 3 = 0 := by
  have h := (linear_stark_effect_n2 ha₀ 1 1).1 2 3
  simpa using h

/-- For `e = 1`, `ℰ = 2` and `a₀ = 1`, the eigenvalue on `(1, -1, 0, 0)/√2` is `6`. -/
example : starkSecularMatrix 1 1 2 *ᵥ ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2), 0, 0] =
    (6 : ℂ) • ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2), 0, 0] := by
  have h := (linear_stark_effect_n2 one_pos 1 2).2.1
  rwa [show ((3 * 1 * 1 * 2 : ℝ) : ℂ) = 6 by norm_num] at h

/-- Without a field the secular matrix is zero. -/
example (a₀ e : ℝ) : starkSecularMatrix a₀ e 0 = 0 := by
  ext i j
  simp [starkSecularMatrix]

/-- For `a₀ = -1` the states vanish, so `⟨2,0,0|z|2,1,0⟩ = 0 ≠ -3 a₀`. -/
example : zMatrixElement (-1) 0 1 = 0 ∧ (0 : ℂ) ≠ ((-3 * (-1) : ℝ) : ℂ) := by
  have hs : Real.sqrt ((-1 : ℝ) ^ 3) = 0 := Real.sqrt_eq_zero'.2 (by norm_num)
  refine ⟨?_, by norm_num⟩
  simp [zMatrixElement, hydrogenN2State, hs]

/-- The states `|2,1,m⟩` vanish at the origin. -/
example (a₀ : ℝ) (i : Fin 4) (hi : i ≠ 0) : hydrogenN2State a₀ i 0 = 0 := by
  fin_cases i
  · exact absurd rfl hi
  all_goals
    simp [hydrogenN2State, PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.hydrogenRadial21]

end PhyslibExtTest.QuantumMechanics.LinearStarkHydrogen
