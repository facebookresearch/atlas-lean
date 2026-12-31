/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.SoilWaterFlux
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checks for linearized soil water flux

A two-layer example reaches both moisture endpoints and the matric potential floor.

## i. Overview

Unequal porosities and exponents distinguish the two nodes. Ice occupies one sixth
of their combined pore space. By varying the deeper potential we can test gravity
drainage, hydrostatic balance and upward flow with identical conductivity.

## ii. Key results

* Both linearized coefficients agree with the exact slopes of the raw law at the limits.
* At zero head gradient, transferring liquid fraction towards the surface gives a
  strictly downward linearized flux.

## iii. Table of contents

* A. A family with ice and unequal layer properties
* B. Signed flux and endpoint derivatives

## iv. References

* The input data and checks are constructed here for `PhyslibExt.EarthScience.SoilWaterFlux`.
-/

open PhyslibExt.EarthScience.SoilWaterFlux

/-! ## A. A family with ice and unequal layer properties -/

/-- The upper moisture ratio is 1/100 and the deeper layer is saturated.
Both potentials reach the floor at `δ = 0`. Node spacing is 2 mm. -/
private noncomputable def sample (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 4) : Column 0 where
  boundary j := 2 * (j.val : ℝ)
  node j := 2 * (j.val : ℝ) + 1
  porosity j := if j.val = 0 then 1 / 2 else 49 / 100
  liquid j := if j.val = 0 then 1 / 200 else 49 / 100
  ice j := if j.val = 0 then 33 / 200 else 0
  exponent j := if j.val = 0 then 1 else 49 / 100
  satPotential j := if j.val = 0 then -1000000 else -100000000 + δ
  satConductivity _ := 320
  surface := by norm_num
  inside := by intro j; fin_cases j <;> norm_num
  pores := by intro j; fin_cases j <;> norm_num
  ice_nonneg := by intro j; fin_cases j <;> norm_num
  storage := by intro j; fin_cases j <;> norm_num
  exponent_pos := by intro j; fin_cases j <;> norm_num
  potential_neg := by
    intro j
    fin_cases j <;> norm_num
    linarith
  sat_pos := by intro i; norm_num
  saturation := by intro j; fin_cases j <;> norm_num
  potential_bound := by
    intro j
    fin_cases j <;> norm_num [Real.rpow_neg_one]
    linarith

/-! ## B. Signed flux and endpoint derivatives -/

-- K = 1, D = 1000/99. The initial flux is -1, 0 and 1 at δ = 0, 2 and 4 respectively.
example (δ x y : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 4) :
    let c := sample δ hδ hδ'
    let G := 1 - δ / 2
    let L := -10000000000 - 1000 / 99 * G
    let U := (100000000 - δ) / 2 - 1000 / 99 * G
    linearizedFlux c 0 x y = -G + L * x + U * y ∧
      HasDerivAt (fun t => flux c 0 (1 / 200 + t * x) (49 / 100 + t * y)) (L * x + U * y) 0 := by
  intro c G L U
  have hk : conductivity c 0 (c.liquid 0) (c.liquid 1) = 1 := by
    norm_num [c, sample, conductivity, iceFraction, ratio, meanPorosity, Real.rpow_neg_one,
      Real.rpow_ofNat]
  have hd : conductivitySlope c 0 = 1000 / 99 := by
    norm_num [c, sample, conductivitySlope, iceFraction, ratio, meanPorosity, Real.rpow_neg_one,
      Real.rpow_ofNat]
  have hg : gradient c 0 (c.liquid 0) (c.liquid 1) = G := by
    norm_num [G, c, sample, gradient, potential, spacing, Real.rpow_neg_one]
    ring
  have hl : shallowSlope c 0 = L := by
    change -(conductivity c 0 (c.liquid 0) (c.liquid 1) / spacing c 0) * potentialSlope c 0 -
      conductivitySlope c 0 * gradient c 0 (c.liquid 0) (c.liquid 1) = L
    rw [hk, hd, hg]
    norm_num [L, c, sample, spacing, potentialSlope, potential, Real.rpow_neg_one]
  have hu : deepSlope c 0 = U := by
    change conductivity c 0 (c.liquid 0) (c.liquid 1) / spacing c 0 * potentialSlope c 1 -
      conductivitySlope c 0 * gradient c 0 (c.liquid 0) (c.liquid 1) = U
    rw [hk, hd, hg]
    norm_num [U, c, sample, spacing, potentialSlope, potential]
    ring
  constructor
  · rw [linearizedFlux, hl, hu]
    change -conductivity c 0 (c.liquid 0) (c.liquid 1) * gradient c 0 (c.liquid 0) (c.liquid 1) +
      L * x + U * y = _
    rw [hk, hg, neg_one_mul]
  · rw [← hl, ← hu]
    exact hasDerivAt_flux c 0 x y

-- The two increments sum to zero, so the common conductivity correction cancels.
example {n : ℕ} (c : Column n) (i : Fin (n + 1)) {x : ℝ} (hx : 0 < x)
    (hg : gradient c i (c.liquid i.castSucc) (c.liquid i.succ) = 0) :
    linearizedFlux c i x (-x) < 0 := by
  rw [linearizedFlux, flux, hg, mul_zero, zero_add, mul_neg, ← sub_eq_add_neg, sub_lt_zero]
  exact mul_lt_mul_of_pos_right (shallowSlope_lt_deepSlope c i) hx
