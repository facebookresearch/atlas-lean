/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.KomlosDiscrepancyBdg2019NumericalSqrtLogUpperBoundHolds

/-!
# Tests for the numerical Komlós bound

The witnesses give a bound at the threshold and a signing in the next dimension.
-/

open scoped ENNReal
open KomlosDiscrepancyWanted MatrixDiscrepancy

example : ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 3 ≤ N ∧
    dimensionConstant N ≤ ENNReal.ofReal (c * Real.sqrt (Real.log N)) ∧
    ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ, ColumnAdmissible A →
      ∃ x : Fin (N + 1) → Fin 2,
        ‖A.mulVec (fun j => signValue (x j))‖ ≤ c * Real.sqrt (Real.log (N + 1 : ℕ)) := by
  obtain ⟨c, hc, N, hN, hbound⟩ := bdg2019NumericalSqrtLogUpperBound_holds
  refine ⟨c, N, hc, hN, hbound N le_rfl, fun A hA => ?_⟩
  have h := (dimensionConstant_le_iff (N + 1) _).1 (hbound (N + 1) (Nat.le_succ N)) A hA
  obtain ⟨x, hx⟩ := (discrepancy_le_iff A _).1 h
  exact ⟨x, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (Real.sqrt_nonneg _))).1 hx⟩
