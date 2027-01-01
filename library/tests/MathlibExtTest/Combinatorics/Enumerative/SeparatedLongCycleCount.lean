/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SeparatedLongCycleCount
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Two marked cycles of a derangement

At degree two after two derivatives, the two marked labels must each lie in a transposition.
There are two pairings with weight four each, and the unmarked labels contribute a factor $2!$.
-/

namespace MetaMathlibExt

open PowerSeries

example : coeff 2 ((derivative (R := ℚ))^[2] (permExcedanceCycleEGF
    (fun n σ => (IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles 2 n σ) ∧
      cycleQuotientCount σ = 2) 2 1)) = 4 := by
  let A := permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) (2 : ℚ) 1
  have ha : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have hp : IsRAssociatedCyclePerm 1 0 (1 : Equiv.Perm (Fin 0)) := by
      simp [IsRAssociatedCyclePerm]
    simp [A, coeff_permExcedanceCycleEGF, Finset.filter_singleton, hp, excedanceCount]
  have hz := constantCoeff_logOf ha
  have hs : HasSubst (A - 1) := HasSubst.of_constantCoeff_zero' (by simp [ha])
  have he : subst (logOf A) (exp ℚ) = A := by
    rw [logOf_eq, ← subst_comp_subst_apply HasSubst.log hs, subst_exp_log,
      ← coe_substAlgHom hs, map_add, map_one, coe_substAlgHom, subst_X hs]
    ring
  rw [rAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative 2 1 2 2 le_rfl le_rfl
    (logOf A) hz he]
  let E := permExcedanceCycleEGF (fun _ _ => True) (2 : ℚ) 1
  have h0 : coeff 0 E = 1 := coeff_zero_permExcedanceCycleEGF_true _ _
  have h1 : coeff 1 E = 1 := by simp [E, coeff_permExcedanceCycleEGF, excedanceCount]
  change coeff 2 (C _ * (E - _) ^ 2 * _) = 4
  norm_num [excedanceCount, pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, h0, h1]

-- A single marked label and one further long cycle cannot fit on two labels.
example (L : PowerSeries ℚ) (h0 : constantCoeff L = 0)
    (hL : subst L (exp ℚ) = permExcedanceCycleEGF (IsRAssociatedCyclePerm 1) (2 : ℚ) 1) :
    coeff 1 (derivative (permExcedanceCycleEGF (fun n σ =>
      (IsRAssociatedCyclePerm 1 n σ ∧ FirstPointsInDistinctCycles 1 n σ) ∧
        cycleQuotientCount σ = 2) (2 : ℚ) 1)) = 0 := by
  have h := rAssociatedPermEGF_firstPoints_cycleCount_iterate_derivative 2 1 1 2 le_rfl
    (by decide) L h0 hL
  rw [Function.iterate_one] at h
  rw [h]
  simp [excedanceCount, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coeff_zero_eq_constantCoeff_apply L, h0,
    coeff_zero_permExcedanceCycleEGF_true]

-- The zero length cutoff admits fixed points. Selecting a single cycle recovers the logarithm.
example (x : ℚ) (L : PowerSeries ℚ) (h0 : constantCoeff L = 0)
    (hL : subst L (exp ℚ) = permExcedanceCycleEGF (IsRAssociatedCyclePerm 0) x 1) :
    permExcedanceCycleEGF
      (fun n σ => IsRAssociatedCyclePerm 0 n σ ∧ cycleQuotientCount σ = 1) x 1 = L := by
  simpa using rAssociatedPermEGF_cycleCount_eq x 0 1 L h0 hL

-- For any positive length cutoff, zero cycles still gives the empty permutation alone.
example (x : ℚ) (r : ℕ) (L : PowerSeries ℚ) (h0 : constantCoeff L = 0)
    (hL : subst L (exp ℚ) = permExcedanceCycleEGF (IsRAssociatedCyclePerm (r + 1)) x 1) :
    permExcedanceCycleEGF
      (fun n σ => IsRAssociatedCyclePerm (r + 1) n σ ∧ cycleQuotientCount σ = 0) x 1 = 1 := by
  simpa using rAssociatedPermEGF_cycleCount_eq x (r + 1) 0 L h0 hL

end MetaMathlibExt
