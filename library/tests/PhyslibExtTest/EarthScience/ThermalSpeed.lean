/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.ThermalSpeed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rising thermal with unbounded initial speed

The two bulk quantities vanish at the virtual origin even though the speed diverges.

## i. Overview

Take `m = 1`, `a = B = 3/2` and `R(t) = √t`. For positive time the volume is
`V(t) = (√t)³` and the speed is `w(t) = 1/√t`. Thus `V(t)w(t) = t`.

## ii. Key results

The example proves the right limit of the speed is positive infinity. It checks
both balances and both zero limits, then applies the speed formula at time four.

## iii. Table of contents

- A. The virtual origin and the speed at time four

## iv. References

- `PhyslibExt.EarthScience.ThermalSpeed`
-/

open Filter Real Topology PhyslibExt.EarthScience.ThermalSpeed

/-! ## A. The virtual origin and the speed at time four -/

example :
    let w : ℝ → ℝ := fun t => (√t)⁻¹
    Tendsto w (𝓝[>] 0) atTop ∧
      (9 / (4 * (3 / 2 : ℝ) ^ 3)) ^ (1 / 4 : ℝ) *
        ((3 / 2 : ℝ) ^ (1 / 4 : ℝ) / √4) = 1 / 2 := by
  intro w
  let V : ℝ → ℝ := fun t => (√t) ^ 3
  have hQ (t : ℝ) (ht : 0 < t) : V t * w t = t := by
    dsimp [V, w]
    rw [pow_succ, sq_sqrt ht.le, mul_assoc, mul_inv_cancel₀ (sqrt_pos.mpr ht).ne', mul_one]
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h₀.sqrt
  have hV₀ : Tendsto V (𝓝[>] 0) (𝓝 0) := by simpa [V] using hr.pow 3
  have hQ₀ : Tendsto (fun t => V t * w t) (𝓝[>] 0) (𝓝 0) := by
    refine h₀.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using (hQ t ht).symm
  have hdV (t : ℝ) (ht : 0 < t) : HasDerivAt V (3 / 2 * (√t) ^ 2 * w t) t := by
    refine ((hasDerivAt_sqrt ht.ne').pow 3).congr_deriv ?_
    norm_num [w, div_eq_mul_inv, mul_inv_rev]
    ring
  have hdQ (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u => (3 / 2 : ℝ) * (V u * w u)) (3 / 2) t := by
    refine (hasDerivAt_const_mul (x := t) (3 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [hQ u hu]
  constructor
  · have hpos : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hr, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht using sqrt_pos.mpr ht
    exact tendsto_inv_nhdsGT_zero.comp hpos
  · have h := thermal_speed (m := 1) (a := 3 / 2) (B := 3 / 2) (R := Real.sqrt)
      (V := V) (w := w) (t := 4) zero_lt_one (by norm_num) (by norm_num)
      (fun _ ht => sqrt_pos.mpr ht) (fun _ ht => inv_pos.mpr (sqrt_pos.mpr ht))
      (fun _ _ => (one_mul _).symm) hdV hdQ hV₀ hQ₀ (by norm_num)
    have hr₄ : √(4 : ℝ) = 2 := (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [one_pow, mul_one] at h
    rw [← h]
    simp [w, hr₄, one_div]
