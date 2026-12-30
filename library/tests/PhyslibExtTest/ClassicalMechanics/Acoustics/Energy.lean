/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.Acoustics.Energy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for energy in linear acoustics

Two examples with nonzero flux divergence or nonzero flux.

## i. Overview

The first solution expands uniformly on a ball during a bounded interval. The second has a
negative longitudinal velocity at the observation point, yet transports energy forwards.

## ii. Key results

Examples using `Acoustics.local_energy_conservation` and `Acoustics.plane_wave_energy_partition`.

## iii. Table of contents

- A. Uniform expansion
- B. Negative velocity in a travelling wave

## iv. References

The examples use the conventions of `PhyslibExt.ClassicalMechanics.Acoustics.Energy`.
-/

open Acoustics

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-! ## A. Uniform expansion -/

/-- With `u(x,t) = x`, the divergence is three. For density and sound speed both two, take
`ρ₁ = -6t` and `p₁ = -24t`. At time two the flux divergence cancels a nonzero energy derivative. -/
example {x : V} (hx : x ∈ Metric.ball (0 : V) 1) :
    deriv (fun s : ℝ => 2 / 2 * ‖x‖ ^ 2 + (-24 * s) ^ 2 / (2 * 2 * 2 ^ 2)) 2 +
      divergence ℝ (fun y : V => (-24 * 2 : ℝ) • y) x = 0 := by
  refine local_energy_conservation (ρ₀ := 2) (p₀ := 100) (c := 2)
    (ρ₁ := fun z => -6 * z.2) (p₁ := fun z => -24 * z.2) (u := Prod.fst)
    (by norm_num) (by norm_num) (by norm_num) Metric.isOpen_ball
    (isOpen_Ioo (a := (1 : ℝ)) (b := 3)) Set.ordConnected_Ioo
    (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ hx (by norm_num)
  · intro y _ s _
    have hd : divergence ℝ (fun z : V => z) y = 3 := by
      change LinearMap.trace ℝ V (fderiv ℝ id y).toLinearMap = 3
      rw [fderiv_id]
      change LinearMap.trace ℝ V LinearMap.id = 3
      norm_num [LinearMap.trace_id, finrank_euclideanSpace_fin]
    rw [deriv_const_mul_id, hd]
    norm_num
  · intro y _ s _
    simp [gradient_fun_const]
  · intro y _ s _
    ring

/-! ## B. Negative velocity in a travelling wave -/

/-- At the origin and time one, the identity profile at speed three gives `u = -3`.
The two densities are nine each, with flux `54 • n` rather than its negative. -/
example {n : V} (hn : ‖n‖ = 1) :
    2 / 2 * ‖(-3 : ℝ) • n‖ ^ 2 = 9 ∧ (-18 : ℝ) ^ 2 / (2 * 2 * 3 ^ 2) = 9 ∧
      (-18 : ℝ) • (-3 : ℝ) • n = (54 : ℝ) • n := by
  obtain ⟨hKW, hW, hflux⟩ := plane_wave_energy_partition (ρ₀ := 2) (c := 3)
    (by norm_num) (by norm_num) hn (U := id) contDiff_id 0 1
  have hK := hKW.trans hW
  norm_num at hK hW hflux ⊢
  exact ⟨hK, hflux⟩
