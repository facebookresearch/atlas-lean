/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.DrudeHallCoefficient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Hall coefficient of the Drude model

* Electrons (`q = -1`) of density `n = 2`, mass `m = 1` and relaxation time `τ = 1` moving with
  velocity `v = (1, 0, 0)` in the field `B = (0, 0, 3)` are in a steady state with
  `E = (-1, 3, 0)`; their current is `j = (-2, 0, 0)`, and `drude_hall_coefficient` gives the
  Hall coefficient `-1/2`, which is negative.
* With no relaxation, `τ = 0`, which `drude_hall_coefficient` excludes, the steady state of a
  unit charge with `v = (1, 0, 0)` in `B = (0, 0, 1)` has `E = (0, 1, 0)`, and
  `drude_hall_coefficient_of_ne_zero_of_pos` still gives the Hall coefficient `1`.
-/

namespace DomainsTest.Physics.DrudeHallCoefficient

open Matrix WantedExt.Physics

/-- The electron steady state: `E = (-1, 3, 0)`, `v = (1, 0, 0)`, `B = (0, 0, 3)`. -/
theorem electron_steady :
    (-1 : ℝ) • (![-1, 3, 0] + ![1, 0, 0] ⨯₃ ![0, 0, 3]) - (1 / 1 : ℝ) • ![1, 0, 0] =
      (0 : Fin 3 → ℝ) := by
  funext i
  fin_cases i <;> simp [cross_apply]

/-- The electron current: `j = (n q) v = (-2, 0, 0)`. -/
theorem electron_current : ((2 : ℝ) * -1) • (![1, 0, 0] : Fin 3 → ℝ) = ![-2, 0, 0] := by
  funext i
  fin_cases i <;> simp

/-- For electrons the Hall coefficient is `1 / (n q) = -1/2`, and it is negative. -/
theorem electron_hall_coefficient :
    (![-1, 3, 0] : Fin 3 → ℝ) 1 / (-2 * 3) = -1 / 2 ∧
      ¬ 0 < (![-1, 3, 0] : Fin 3 → ℝ) 1 / (-2 * 3) := by
  have h := (drude_hall_coefficient (q := -1) (m := 1) (n := 2) (τ := 1) (b := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) electron_steady).2 (-2)
    (by norm_num) electron_current
  obtain ⟨-, -, -, hb⟩ := h
  obtain ⟨hR, hsign, -⟩ := hb (by norm_num)
  refine ⟨by rw [hR]; norm_num, fun hpos => ?_⟩
  have := hsign.mp hpos
  norm_num at this

/-- The steady state without relaxation: `E = (0, 1, 0)`, `v = (1, 0, 0)`, `B = (0, 0, 1)`. -/
theorem frictionless_steady :
    (1 : ℝ) • (![0, 1, 0] + ![1, 0, 0] ⨯₃ ![0, 0, 1]) - (1 / 0 : ℝ) • ![1, 0, 0] =
      (0 : Fin 3 → ℝ) := by
  funext i
  fin_cases i <;> simp [cross_apply]

/-- Without relaxation the Hall coefficient of a unit charge of unit density is `1`. -/
theorem frictionless_hall_coefficient : (![0, 1, 0] : Fin 3 → ℝ) 1 / (1 * 1) = 1 := by
  have h := (drude_hall_coefficient_of_ne_zero_of_pos (q := 1) (m := 1) (n := 1) (τ := 0)
    (b := 1) (by norm_num) (by norm_num) frictionless_steady).2 1 (by norm_num)
    (by funext i; fin_cases i <;> simp)
  obtain ⟨-, -, -, hb⟩ := h
  rw [(hb (by norm_num)).1]
  norm_num

end DomainsTest.Physics.DrudeHallCoefficient
