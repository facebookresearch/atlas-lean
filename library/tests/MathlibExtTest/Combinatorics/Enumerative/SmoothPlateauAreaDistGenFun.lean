/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SmoothPlateauAreaDist

open MetaMathlibExt Polynomial

-- The words 212 and 222 contribute q^5 and q^6, respectively.
example : PowerSeries.coeff 3 (PowerSeries.mk (fun m => smoothPlateauAreaDist m 2)) =
    X ^ 5 + X ^ 6 := by
  have h₁ := (smoothPlateauAreaDist_recurrence 2 2 le_rfl le_rfl).2
  have h₂ : smoothPlateauAreaDist 2 2 = X ^ 2 * X ^ 2 := by
    simpa [(h₁ 2 (by decide)).2] using (smoothPlateauAreaDist_recurrence 2 2 le_rfl le_rfl).1
  rw [PowerSeries.coeff_mk]
  have h₃ := (smoothPlateauAreaDist_recurrence 3 2 (by decide) le_rfl).1
  rw [h₃, h₂]
  simp [(h₁ 1 le_rfl).1, (h₁ 2 (by decide)).2]
  ring

-- On the fraction side, the x² coefficient of the inverse at height two is q^4 + q^3.
-- The q^3 term comes from the lower inverse's constant coefficient, not the word count.
example : PowerSeries.coeff 3 (PowerSeries.C (X ^ 2) * PowerSeries.X *
      PowerSeries.invOfUnit
        (capacityContinuedFractionDen (1 - PowerSeries.C X * PowerSeries.X) 2) 1) =
    X ^ 5 + X ^ 6 := by
  let B : PowerSeries ℤ[X] := 1 - PowerSeries.C X * PowerSeries.X
  let K := capacityContinuedFractionDen B 2
  let V := PowerSeries.invOfUnit K 1
  let U := PowerSeries.invOfUnit (capacityContinuedFractionDen B 1) 1
  let W (a : ℤ[X]) : PowerSeries ℤ[X] := PowerSeries.C a * PowerSeries.X
  have hK : PowerSeries.constantCoeff K = 1 :=
    constantCoeff_capacityContinuedFractionDen B (by simp [B]) 2
  have hVU : K * V = 1 := PowerSeries.mul_invOfUnit _ 1 (by simpa using hK)
  have hden : K = 1 - W (X ^ 2) * (1 + W X * U) := by
    simpa only [K, W, U, zero_add, pow_one] using capacityContinuedFractionDen_eq_sub_mul B 0
  have hV : V = 1 + W (X ^ 2) * (V + W X * (U * V)) := by
    rw [hden] at hVU
    linear_combination hVU
  have hW (n : ℕ) (a : ℤ[X]) (G : PowerSeries ℤ[X]) :
      PowerSeries.coeff (n + 1) (W a * G) = a * PowerSeries.coeff n G := by
    rw [show W a * G = PowerSeries.C a * (PowerSeries.X * G) by simp only [W, mul_assoc],
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hV₁ : PowerSeries.coeff 1 V = X ^ 2 := by
    have h := congrArg (PowerSeries.coeff 1) hV
    rw [map_add, hW 0, map_add] at h
    simpa [PowerSeries.coeff_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, W, U, V] using h
  have hV₂ : PowerSeries.coeff 2 V = X ^ 4 + X ^ 3 := by
    have h := congrArg (PowerSeries.coeff 2) hV
    rw [map_add, hW 1, map_add, hW 0, hV₁] at h
    simp [PowerSeries.coeff_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, U, V] at h
    rw [h]
    ring
  change PowerSeries.coeff 3 (W (X ^ 2) * V) = _
  rw [hW 2, hV₂]
  ring

example : PowerSeries.mk (fun m => smoothPlateauAreaDist m 2) =
    PowerSeries.C (X ^ 2) * PowerSeries.X * PowerSeries.invOfUnit
      (capacityContinuedFractionDen (1 - PowerSeries.C X * PowerSeries.X) 2) 1 :=
  smoothPlateauAreaDist_genFun 2 (by decide)
