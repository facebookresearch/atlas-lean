/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointsPermEGFCycleCountIterateDerivative

namespace MetaMathlibExt

private noncomputable abbrev singleCycle : PowerSeries ℚ :=
  permExcedanceCycleEGF (fun n σ => 0 < n ∧ ∀ i j, σ.SameCycle i j) 2 1

private theorem singleCycle_zero : PowerSeries.constantCoeff singleCycle = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, singleCycle, coeff_permExcedanceCycleEGF]
  simp

-- Two distinguished cycles and two further cycles give the divided square.
example :
    (PowerSeries.derivative (R := ℚ))^[2]
      (permExcedanceCycleEGF
        (fun n σ => ((∀ i : Fin n, σ i = i → (i : ℕ) < 2) ∧
          FirstPointsInDistinctCycles 2 n σ) ∧ cycleQuotientCount σ = 4) 2 1) =
      (permExcedanceCycleEGF (fun _ _ => True) 2 1 *
        PowerSeries.exp ℚ) ^ 2 *
        ((2 : ℚ)⁻¹ • (singleCycle - PowerSeries.X) ^ 2) := by
  rw [fixedPointsPermEGF_cycleCount_iterate_derivative (2 : ℚ) 2 4 (by decide)
    singleCycle singleCycle_zero (exp_circularPermEGF_eq_permEGF 2),
    show (2 : ℚ) - 1 = 1 by rw [← one_add_one_eq_two, add_sub_cancel_right]]
  simp

-- If every cycle is distinguished, the undistinguished factor disappears.
example :
    (PowerSeries.derivative (R := ℚ))^[2]
      (permExcedanceCycleEGF
        (fun n σ => ((∀ i : Fin n, σ i = i → (i : ℕ) < 2) ∧
          FirstPointsInDistinctCycles 2 n σ) ∧ cycleQuotientCount σ = 2) 2 1) =
      (permExcedanceCycleEGF (fun _ _ => True) 2 1 *
        PowerSeries.exp ℚ) ^ 2 := by
  rw [fixedPointsPermEGF_cycleCount_iterate_derivative (2 : ℚ) 2 2 (by decide)
    singleCycle singleCycle_zero (exp_circularPermEGF_eq_permEGF 2),
    show (2 : ℚ) - 1 = 1 by rw [← one_add_one_eq_two, add_sub_cancel_right]]
  simp

-- With no distinguished points the single cycle cannot be a singleton.
example :
    permExcedanceCycleEGF
      (fun n σ => (∀ i : Fin n, σ i ≠ i) ∧ cycleQuotientCount σ = 1) 2 1 =
      singleCycle - PowerSeries.X := by
  have h := fixedPointsPermEGF_cycleCount_iterate_derivative (2 : ℚ) 0 1 (by decide)
    singleCycle singleCycle_zero (exp_circularPermEGF_eq_permEGF 2)
  simp only [Function.iterate_zero_apply, pow_zero, one_mul, Nat.sub_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one] at h
  rw [← h]
  ext n
  rw [coeff_permExcedanceCycleEGF, coeff_permExcedanceCycleEGF]
  simp [FirstPointsInDistinctCycles]

end MetaMathlibExt
