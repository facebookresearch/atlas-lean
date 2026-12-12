/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.EvolutionarySafety
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-!
# Examples of the evolutionary safety condition

* With `h = 2`, natural mutation rate `u₀ = 1 / 4` and a doubling `s = 2` of the mutation rate, the
  threshold `log s / (h u₀ (s - 1))` is `2 log 2 ≈ 1.39`: with `m = 2` lethal positions the
  doubling is evolutionarily safe in the first-order approximation, with `m = 1` it is not.
* With `h = 2` and `m = 1` the hump of the first-order mutant load is at `u* = 1 / 2`, so from
  `u₀ = 1` every increase `s > 1` of the mutation rate is safe, and the load at `1 / 4` and at `1`
  is below the load at the hump.
* With Lean's `x / 0 = 0`, the first-order risk factor is `0` at the natural rate `u₀ = 0`.
-/

namespace DomainsTest.Biology.Dynamics.EvolutionarySafety

open Domains.Biology.Dynamics.EvolutionarySafety

example : firstOrderRiskFactor 2 2 (1 / 4) (2 * (1 / 4)) < 1 := by
  rw [firstOrderRiskFactor_lt_one_iff 2 (by norm_num) (by norm_num) (by norm_num)]
  have := Real.log_two_lt_d9
  norm_num
  linarith

example : ¬ firstOrderRiskFactor 2 1 (1 / 4) (2 * (1 / 4)) < 1 := by
  rw [firstOrderRiskFactor_lt_one_iff 1 (by norm_num) (by norm_num) (by norm_num)]
  have := Real.log_two_gt_d9
  norm_num
  linarith

example {s : ℝ} (hs : 1 < s) : firstOrderRiskFactor 2 1 1 (s * 1) < 1 :=
  firstOrderRiskFactor_lt_one_of_humpRate_lt (by norm_num) one_pos (by norm_num [humpRate]) hs

example : humpRate 2 1 = 1 / 2 := by norm_num [humpRate]

example : firstOrderMutantLoad 2 1 (1 / 4) < firstOrderMutantLoad 2 1 (humpRate 2 1) :=
  strictMonoOn_firstOrderMutantLoad (by norm_num) (by norm_num [humpRate])
    le_rfl (by norm_num [humpRate])

example : firstOrderMutantLoad 2 1 1 < firstOrderMutantLoad 2 1 (humpRate 2 1) :=
  strictAntiOn_firstOrderMutantLoad (by norm_num) one_pos le_rfl
    (by norm_num [humpRate]) (by norm_num [humpRate])

example (h : ℝ) (m : ℕ) (u₁ : ℝ) : firstOrderRiskFactor h m 0 u₁ = 0 := by
  simp [firstOrderRiskFactor, firstOrderMutantLoad]

end DomainsTest.Biology.Dynamics.EvolutionarySafety
