/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import PhyslibExt.Mechanics.NormalizedTwoImpulse

/-!
# Signed endpoints of a two-impulse transfer

Exact examples separate the minimizing departure from other feasible velocity pairs.

## i. Overview

At radius ratio 49, reversing the transverse velocity preserves the arrival radial
square but changes both impulse magnitudes. A second ratio tests an inward radial
departure with positive energy. These checks concern the endpoint constraints.

## ii. Key results

The minimum at ratio 49 is `18 / 35`. The retrograde boundary costs `18 / 7`.
The inward departure at ratio 4 has cost 2 and strictly positive arrival radial square.

## iii. Table of contents

* A. Opposite directions at the boundary
* B. A nonzero radial component

## iv. References

* `PhyslibExt.Mechanics.NormalizedTwoImpulse`
-/

open PhyslibExt.Mechanics.NormalizedTwoImpulse

/-! ## A. Opposite directions at the boundary -/

private lemma outer_speed : Real.sqrt (1 / 49) = 1 / 7 :=
  (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)

example :
    arrivalRadialSq 49 0 (7 / 5) = 0 ∧ cost 49 0 (7 / 5) = 18 / 35 ∧
    ∀ x y : ℝ, 0 ≤ arrivalRadialSq 49 x y →
      (cost 49 x y ≤ 18 / 35 ↔ x = 0 ∧ y = 7 / 5) := by
  have hh : hohmannSpeed 49 = 7 / 5 := by
    unfold hohmannSpeed
    exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)
  have hc : minimumCost 49 = 18 / 35 := by
    unfold minimumCost
    rw [hh, outer_speed]
    norm_num
  have h := minimum_two_impulse (R := 49) (by norm_num)
  rw [hh, hc] at h
  refine ⟨h.1, h.2.1, ?_⟩
  intro x y hw
  obtain ⟨hle, heq⟩ := h.2.2 x y hw
  exact ⟨fun hcost => heq.mp (le_antisymm hcost hle), fun hv => (heq.mpr hv).le⟩

example : arrivalRadialSq 49 0 (-7 / 5) = 0 ∧ cost 49 0 (-7 / 5) = 18 / 7 := by
  have hw : arrivalRadialSq 49 0 (-7 / 5) = 0 := by norm_num [arrivalRadialSq]
  refine ⟨hw, ?_⟩
  unfold cost
  rw [hw, outer_speed]
  simp only [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq_eq_abs]
  norm_num

/-! ## B. A nonzero radial component -/

example :
    arrivalRadialSq 4 (-9 / 8) 1 = 45 / 64 ∧ cost 4 (-9 / 8) 1 = 2 ∧
      minimumCost 4 < cost 4 (-9 / 8) 1 := by
  have hw : arrivalRadialSq 4 (-9 / 8) 1 = 45 / 64 := by norm_num [arrivalRadialSq]
  refine ⟨hw, ?_, ?_⟩
  · have ho : Real.sqrt (1 / 4) = 1 / 2 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)
    have ha : Real.sqrt (45 / 64 + (1 / 2 - 1 / 4) ^ 2) = 7 / 8 :=
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)
    unfold cost
    rw [hw, ho, ha]
    simp only [sub_self, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs]
    norm_num
  · obtain ⟨hle, heq⟩ := (minimum_two_impulse (R := 4) (by norm_num)).2.2 (-9 / 8) 1
      (by rw [hw]; norm_num)
    exact lt_of_le_of_ne hle fun h => (by norm_num : (-9 / 8 : ℝ) ≠ 0) (heq.mp h.symm).1
