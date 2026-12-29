/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.EmptyingFillingBox
import Mathlib.Tactic.NormNum

/-!
# Tests for the emptying–filling box

## i. Overview

The ambient layer is measured down from the top. Two different interface depths
distinguish its fraction from the mixing efficiency.

## ii. Key results

The checks use the public theorem at arbitrary inputs and at two steady states.
A change in source flux alone breaks the balance.

## iii. Table of contents

- A. Steady states and a failed balance

## iv. References

- `PhyslibExt.EarthScience.EmptyingFillingBox`
-/

open EarthScience

/-! ## A. Steady states and a failed balance -/

example {H h ρa ρm g ρ₀ Q F₀ : ℝ}
    (hH : 0 < H) (hh : 0 < h) (hhH : h < H) (ha : 0 < ρa) (hm : ρa < ρm)
    (hg : 0 < g) (hρ : 0 < ρ₀) (hQ : 0 < Q) (hF : 0 < F₀)
    (hbalance : g * (ρm - ρa) * Q = ρ₀ * F₀) :
    g * (ρm - ρa) * Q * (H - h) / (ρ₀ * F₀ * H) = 1 - h / H :=
  emptying_filling_box_mixing_efficiency hH hh hhH ha hm hg hρ hQ hF hbalance

-- The input power stays at 48000 as the upper layer deepens from 3 to 7.
example :
    (10 : ℝ) * (1003 - 999) * 150 * (8 - 3) / (1000 * 6 * 8) = 5 / 8 ∧
    (10 : ℝ) * (1003 - 999) * 150 * (8 - 7) / (1000 * 6 * 8) = 1 / 8 := by
  constructor <;> rw [emptying_filling_box_mixing_efficiency] <;> norm_num

-- Doubling only the buoyancy source breaks the steady balance and halves the ratio.
example :
    (10 : ℝ) * (1003 - 999) * 150 ≠ 1000 * 12 ∧
    (10 : ℝ) * (1003 - 999) * 150 * (8 - 3) / (1000 * 12 * 8) = 5 / 16 ∧
    (10 : ℝ) * (1003 - 999) * 150 * (8 - 3) / (1000 * 12 * 8) ≠ 1 - 3 / 8 := by
  norm_num
