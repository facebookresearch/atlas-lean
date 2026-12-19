/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
import Mathlib.Tactic.NormNum

/-!
# Tests for the circular-permutation generating function

For three objects, this module checks the formula for arbitrary rational weight and verifies
both the supported coefficient and an off-degree coefficient at weight `2`.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Theorem 8 (`jis-2025-25.5.7-thm-8`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq

open MetaMathlibExt

private theorem three_cycle_series (x : ℚ) :
    permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = 3) x 1 =
      PowerSeries.C (x * (1 + x) / 6) * PowerSeries.X ^ 3 := by
  classical
  have hsum : (∑ σ : Equiv.Perm (Fin 2), x ^ excedanceCount 2 σ) = 1 + x := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by decide
    have hid : excedanceCount 2 (1 : Equiv.Perm (Fin 2)) = 0 := by decide
    have hswap : excedanceCount 2 (Equiv.swap (0 : Fin 2) 1) = 1 := by decide
    rw [huniv]
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by decide
    simp [hne, hid, hswap]
  rw [circularRCyclePermEGF_eq x 3 (by decide), hsum]
  apply congrArg (fun a : ℚ => PowerSeries.C a * PowerSeries.X ^ 3)
  norm_num [Nat.factorial, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem supported_coefficient :
    PowerSeries.coeff 3
      (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = 3)
        (2 : ℚ) 1) = 1 := by
  rw [three_cycle_series, PowerSeries.coeff_C_mul_X_pow]
  norm_num

private theorem unsupported_coefficient :
    PowerSeries.coeff 4
      (permExcedanceCycleEGF (fun n σ => (0 < n ∧ ∀ i j, σ.SameCycle i j) ∧ n = 3)
        (2 : ℚ) 1) = 0 := by
  rw [three_cycle_series, PowerSeries.coeff_C_mul_X_pow]
  simp

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianCircularRCyclePermEGFEq
