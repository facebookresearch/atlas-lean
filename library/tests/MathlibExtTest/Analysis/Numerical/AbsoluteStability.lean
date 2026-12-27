/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.AbsoluteStability
import Mathlib.Tactic

/-!
# Tests for absolute stability and A-stability
-/

open MathlibExt.Analysis.Numerical

-- The implicit Euler region is larger than the left half-plane: `h̄ = 3` has `|1 − 3| = 2 > 1`.
example : (3 : ℂ) ∈ implicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_implicitEuler]
  show 1 < ‖(1 : ℂ) - 3‖
  norm_num

-- `h̄ = 1` is excluded by the degree condition, and `h̄ = 1/2` has the root `2` outside the disk.
example : (1 : ℂ) ∉ implicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_implicitEuler]
  show ¬ 1 < ‖(1 : ℂ) - 1‖
  norm_num
example : (1 / 2 : ℂ) ∉ implicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_implicitEuler]
  show ¬ 1 < ‖(1 : ℂ) - 1 / 2‖
  norm_num

-- The only root at `h̄ = −1` is `1/2`.
example (r : ℂ) : (implicitEuler.stabilityPoly (-1)).IsRoot r ↔ r = 1 / 2 := by
  rw [isRoot_implicitEuler_iff (by norm_num)]; norm_num

-- Explicit Euler is not A-stable: `h̄ = −3` has `Re h̄ < 0` but `|1 + h̄| = 2`.
example : ¬ explicitEuler.IsAStable := fun h => by
  have := h (show (-3 : ℂ) ∈ {hbar : ℂ | hbar.re < 0} by norm_num)
  rw [absoluteStabilityRegion_explicitEuler] at this
  change ‖(1 : ℂ) + -3‖ < 1 at this
  norm_num at this

-- Explicit Euler is absolutely stable at `h̄ = −1`.
example : (-1 : ℂ) ∈ explicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_explicitEuler]
  show ‖(1 : ℂ) + -1‖ < 1
  norm_num

-- Implicit Euler is A-stable, so in particular absolutely stable at `h̄ = −1 + 5i`.
example : (-1 + 5 * Complex.I) ∈ implicitEuler.absoluteStabilityRegion :=
  isAStable_implicitEuler (show (-1 + 5 * Complex.I).re < 0 by simp)

-- The unit-circle boundary is excluded: at `h̄ = 2` the degree condition holds (`1 − 2 ≠ 0`) but
-- the only root is `−1`, of modulus exactly `1`.
example : (2 : ℂ) ∉ implicitEuler.absoluteStabilityRegion := by
  rw [absoluteStabilityRegion_implicitEuler]
  show ¬ 1 < ‖(1 : ℂ) - 2‖
  norm_num
example (r : ℂ) : (implicitEuler.stabilityPoly 2).IsRoot r ↔ r = -1 := by
  rw [isRoot_implicitEuler_iff (by norm_num)]; norm_num

-- At `h̄ = 1` the implicit Euler polynomial is the constant `−1`: it has no roots, and only the
-- degree condition excludes `h̄ = 1`.
example (r : ℂ) : ¬ (implicitEuler.stabilityPoly 1).IsRoot r := by
  rw [Polynomial.IsRoot.def, eval_stabilityPoly_implicitEuler]; norm_num
example : (implicitEuler.stabilityPoly 1).degree ≠ (1 : ℕ) := fun h => by
  have := (degree_stabilityPoly_implicitEuler_eq_one_iff 1).mp h
  norm_num at this

-- The degree condition, not a coefficient test, governs raw records: with `ρ = z (z − 1/2)` and
-- `σ = 0` the coefficient of `z` is `−1/2 ≠ 0` and both roots lie inside the disk, but the degree
-- is `2`, so the record is not absolutely stable for `k = 1`.
private noncomputable def rawRecord : LinearMultistepData 1 where
  IsExplicit := True
  rho := Polynomial.X * (Polynomial.X - Polynomial.C (1 / 2))
  sigma := 0
  IsTrace _ _ _ _ _ _ := True

example : ¬ rawRecord.IsAbsolutelyStable 0 := by
  rintro ⟨hdeg, -⟩
  have : (rawRecord.stabilityPoly 0).degree = 2 := by
    simp only [LinearMultistepData.stabilityPoly, rawRecord, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_sub, Polynomial.map_C, map_zero,
      zero_mul, sub_zero]
    compute_degree!
  rw [this] at hdeg
  exact absurd hdeg (by decide)
