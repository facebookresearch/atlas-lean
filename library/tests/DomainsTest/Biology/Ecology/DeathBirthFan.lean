/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DeathBirthFan
import Mathlib.Tactic.NormNum

/-!
# Tests for the Fan graph

* The Fan `F_{2,2}` on five vertices: hub `0`, blades `{1, 2}` and `{3, 4}`. The weight from the
  hub to vertex `3` is `ε`, the weights from `1` to `2` and from `4` to `3` are `1`, the weight from
  `2` to `3` is `0`, and the diagonal entry at `4` is `0`. The hub has weighted degree `4 ε` and
  vertex `3` has `1 + ε`.
* The Fan `F_{3,2}` is isothermal at `ε = 1/5` and not at `ε = 1/3`.
* The closed form for the Fan in the limit `ε → 0` at `n = m = 2` and `r = 2` is `16/45`, below the
  complete graph's `32/75` on five vertices.
-/

namespace DomainsTest.Biology.Ecology.DeathBirthFan

open Domains.Biology.Ecology.DeathBirthFan
open Domains.Biology.Ecology.DeathBirthWeakSelection (vertexWeight completeFixation)
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (moranFixation)

/-! ### The Fan on five vertices -/

-- The hub is joined to blade vertex `3` with weight `ε`.
example (ε : ℝ) : fanWeights 2 2 ε 0 3 = ε := by
  simp [fanWeights]

-- Vertices `1` and `2` form a blade, as do `3` and `4`.
example (ε : ℝ) : fanWeights 2 2 ε 1 2 = 1 ∧ fanWeights 2 2 ε 4 3 = 1 := by
  simp [fanWeights]

-- Vertices `2` and `3` lie on different blades, and the diagonal entry at vertex `4` is `0`.
example (ε : ℝ) : fanWeights 2 2 ε 2 3 = 0 ∧ fanWeights 2 2 ε 4 4 = 0 := by
  simp [fanWeights]

-- Weighted degrees: `4 ε` at the hub and `1 + ε` at vertex `3`.
example (ε : ℝ) :
    vertexWeight (fanWeights 2 2 ε) 0 = 4 * ε ∧ vertexWeight (fanWeights 2 2 ε) 3 = 1 + ε := by
  constructor
  · rw [vertexWeight_fanWeights_zero]
    norm_num
  · have h := vertexWeight_fanWeights_succ (n := 2) (m := 2) (ε := ε) 2
    norm_num at h
    exact h

/-! ### Isothermal Fans -/

-- `F_{3,2}` is isothermal at `ε = (2 - 1) / (6 - 1) = 1/5`: all its weighted degrees are equal.
example :
    ∀ i j, vertexWeight (fanWeights 3 2 (1 / 5)) i = vertexWeight (fanWeights 3 2 (1 / 5)) j :=
  (fanWeights_isothermal_iff (by norm_num) (by norm_num)).2 (by norm_num)

-- At `ε = 1/3`, `F_{3,2}` is not isothermal: its weighted degrees are not all equal.
example : ¬ ∀ i j,
    vertexWeight (fanWeights 3 2 (1 / 3)) i = vertexWeight (fanWeights 3 2 (1 / 3)) j := by
  rw [fanWeights_isothermal_iff (by norm_num) (by norm_num)]
  norm_num

/-! ### The closed form in the limit `ε → 0` -/

example : fanLimitFixation 2 2 2 = 16 / 45 ∧ completeFixation 5 2 = 32 / 75 := by
  norm_num [fanLimitFixation, completeFixation, moranFixation]

end DomainsTest.Biology.Ecology.DeathBirthFan
