/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Separations.CountercurrentBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Domains.Chemistry.Separations.CountercurrentBalance

-- Two stages, with different carrier flows and nonconstant component flows.
example : (2 : ℝ) * 1 + 1 * 9 = 2 * 3 + 1 * 5 := by
  let x (k : ℕ) : ℝ := k + 1
  let y (k : ℕ) : ℝ := 2 * (k : ℝ) + 3
  have hstage (k : ℕ) (_ : k < 2) :
      (2 : ℝ) * x k + 1 * y (k + 2) = 2 * x (k + 1) + 1 * y (k + 1) := by
    dsimp only [x, y]
    push_cast
    ring
  have h := external_component_balance 2 (fun _ => 2) (fun _ => 1) x y hstage
  change (2 : ℝ) * x 0 + 1 * y 3 = 2 * x 2 + 1 * y 1 at h
  simpa only [show x 0 = 1 by norm_num [x], show x 2 = 3 by norm_num [x],
    show y 3 = 9 by norm_num [y], show y 1 = 5 by norm_num [y]] using h

-- In a two-stage balance, both carriers vary by cut, while the net component flow is constant.
example : (2 : ℝ) * (1 / 2) + 5 * (1 / 2) = 6 * (1 / 2) + 1 * (1 / 2) := by
  let L (k : ℕ) : ℝ := 2 * (k : ℝ) + 2
  let V (j : ℕ) : ℝ := 2 * (j : ℝ) - 1
  let x : ℕ → ℝ := fun _ => 1 / 2
  have hstage (k : ℕ) (_ : k < 2) :
      L k * x k + V (k + 2) * x (k + 2) = L (k + 1) * x (k + 1) + V (k + 1) * x (k + 1) := by
    dsimp only [L, V, x]
    push_cast
    ring
  have h := external_component_balance 2 L V x x hstage
  change L 0 * (1 / 2) + V 3 * (1 / 2) = L 2 * (1 / 2) + V 1 * (1 / 2) at h
  simpa only [show L 0 = 2 by norm_num [L], show L 2 = 6 by norm_num [L],
    show V 3 = 5 by norm_num [V], show V 1 = 1 by norm_num [V]] using h

-- A single stage has exactly the four boundary streams.
example (L V x y : ℕ → ℝ)
    (h : L 0 * x 0 + V 2 * y 2 = L 1 * x 1 + V 1 * y 1) :
    L 0 * x 0 + V 2 * y 2 = L 1 * x 1 + V 1 * y 1 := by
  apply external_component_balance 1 L V x y
  intro k hk
  have hk₀ : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
  subst k
  exact h
