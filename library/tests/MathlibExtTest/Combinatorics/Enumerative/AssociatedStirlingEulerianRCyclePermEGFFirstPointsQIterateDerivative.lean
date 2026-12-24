/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianRCyclePermEGFFirstPointsQIterateDerivative

namespace MetaMathlibExt

open PowerSeries

private theorem exp_X_sq :
    PowerSeries.subst (PowerSeries.X ^ 2) (PowerSeries.exp ℚ) =
      permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 1 := by
  rw [fixedPointFreeInvolutionEGF_q_eq_exp]
  norm_num [Algebra.smul_def]

example :
    permExcedanceCycleEGF
      (fun n σ => IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 0 n σ) (2 : ℚ) 3 =
      PowerSeries.subst (PowerSeries.C 3 * PowerSeries.X ^ 2) (PowerSeries.exp ℚ) := by
  simpa using rCyclePermEGF_firstPoints_q_iterate_derivative (2 : ℚ) 3 2 0 (by decide)
    (PowerSeries.X ^ 2) (by simp) exp_X_sq

private theorem derivative_two_marked :
    (PowerSeries.derivative (R := ℚ))^[2]
      (permExcedanceCycleEGF
        (fun n σ => IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ) (2 : ℚ) 3) =
      PowerSeries.C 36 * PowerSeries.X ^ 2 *
        PowerSeries.subst (PowerSeries.C 3 * PowerSeries.X ^ 2) (PowerSeries.exp ℚ) := by
  have h (σ : Equiv.Perm (Fin 1)) : excedanceCount 1 σ = 0 := by
    simp [excedanceCount, show ∀ i : Fin 1, σ i = i from fun i => Subsingleton.elim _ _]
  have he := rCyclePermEGF_firstPoints_q_iterate_derivative (2 : ℚ) 3 2 2 (by decide)
    (PowerSeries.X ^ 2) (by simp) exp_X_sq
  norm_num [h, Fintype.card_unique] at he
  exact he

example :
    PowerSeries.coeff 2 ((PowerSeries.derivative (R := ℚ))^[2]
      (permExcedanceCycleEGF
        (fun n σ => IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ) (2 : ℚ) 3)) = 36 := by
  rw [derivative_two_marked, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [ite_eq_left (le_rfl : 2 ≤ 2), Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff]
  have h0 : PowerSeries.constantCoeff
      (PowerSeries.C 3 * PowerSeries.X ^ 2 : PowerSeries ℚ) = 0 := by
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by decide : (2 : ℕ) ≠ 0),
      mul_zero]
  have hc : PowerSeries.constantCoeff
      (PowerSeries.subst (PowerSeries.C 3 * PowerSeries.X ^ 2)
        (PowerSeries.exp ℚ) : PowerSeries ℚ) = 1 :=
    (PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := ℚ)
      h0 (PowerSeries.exp ℚ)).trans (by simp)
  rw [hc, mul_one]

example :
    PowerSeries.coeff 1 ((PowerSeries.derivative (R := ℚ))^[2]
      (permExcedanceCycleEGF
        (fun n σ => IsRCyclePerm 2 n σ ∧ FirstPointsInDistinctCycles 2 n σ) (2 : ℚ) 3)) = 0 := by
  rw [derivative_two_marked, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  norm_num

end MetaMathlibExt
