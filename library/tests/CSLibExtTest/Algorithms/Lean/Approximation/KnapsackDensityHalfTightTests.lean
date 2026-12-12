/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.KnapsackDensityHalfTight
import all Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the tightness of the density half-approximation

The tight family `(n + 1, n + 1), (n, n), (n, n)` with capacity `2n` is evaluated at `n = 1`,
where the density order is the index order and the rule is optimal (`2 = 2`), and at `n = 2, 6,
10`, where the rule returns `n + 1` against the optimum `2n` of the verified dynamic program
`solve`. The general theorems are instantiated at `n = 5` and `n = 50`, the limit `1/2` over `ℝ`,
and the no-better-factor theorem at `α = 3/5` over `ℚ`, whose witness `n = 6` is checked by hand.

For the prefix alone on `(1, 2), (W, W)`: at `W = 3` and `W = 4` twice the prefix still reaches
the optimum `W`, while at `W = 5` it falls below, as `two_mul_greedyPrefix_lt_solve` states for
every `W ≥ 5`. The rule itself returns `W` in all three cases.
-/

namespace CSLibExtTest.Algorithms.Lean.Approximation.KnapsackDensityHalfTight

open Cslib.Algorithms.Lean.TimeM.Knapsack

/-- `n = 1`: the items `(2, 2), (1, 1), (1, 1)` all have density `1`, the order is by index, and
the rule returns `2`, which is optimal. -/
example : tightItems 1 = [⟨2, 2⟩, ⟨1, 1⟩, ⟨1, 1⟩] ∧
    densityOrder (tightItems 1) 2 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] ∧
    (densityHalf (tightItems 1) 2).chosen = {⟨0, by decide⟩} ∧
    (densityHalf (tightItems 1) 2).value = 2 := by
  decide +kernel

example : (solve (tightItems 1) 2).ret.value = 2 := by decide

/-- `n = 2`: the rule returns `3`, the optimum is `4` at `{1, 2}`. -/
example : greedyPrefix (tightItems 2) 4 = {⟨0, by decide⟩} ∧
    bestSingleton (tightItems 2) 4 = {⟨0, by decide⟩} ∧
    (densityHalf (tightItems 2) 4).value = 3 := by
  decide +kernel

example : (solve (tightItems 2) 4).ret.value = 4 ∧
    (solve (tightItems 2) 4).ret.chosen = {⟨1, by decide⟩, ⟨2, by decide⟩} := by
  decide

/-- `n = 10`: `11` against `20`. -/
example : (densityHalf (tightItems 10) 20).value = 11 := by decide +kernel

example : (solve (tightItems 10) (2 * 10)).ret.value = 20 := solve_tightItems 10

/-- The general statements at `n = 5`. -/
example : (densityHalf (tightItems 5) (2 * 5)).value = 6 ∧
    (solve (tightItems 5) (2 * 5)).ret.value = 10 :=
  ⟨(densityHalf_tightItems (by norm_num)).2.2.2, solve_tightItems 5⟩

/-- At `n = 50` the loss is `51` against `100`, within the factor two. -/
example : (densityHalf (tightItems 50) (2 * 50)).value = 51 ∧
    (solve (tightItems 50) (2 * 50)).ret.value = 100 ∧
    (solve (tightItems 50) (2 * 50)).ret.value ≤
      2 * (densityHalf (tightItems 50) (2 * 50)).value :=
  ⟨(densityHalf_tightItems (n := 50) (by norm_num)).2.2.2, solve_tightItems 50,
    solve_value_le_two_mul_densityHalf _ (tightItems_pos (by norm_num)) (2 * 50)⟩

/-- The ratio tends to `1/2` over `ℝ`. -/
example : Filter.Tendsto
    (fun n : Nat => ((densityHalf (tightItems n) (2 * n)).value : ℝ) /
      (solve (tightItems n) (2 * n)).ret.value)
    Filter.atTop (nhds (1 / 2)) :=
  tendsto_densityHalf_div_solve_tightItems

/-- No factor `3/5` holds for the rule over `ℚ`. -/
example : ∃ items : List Item, ∃ capacity : Nat, (∀ x ∈ items, 0 < x.weight) ∧
    ((densityHalf items capacity).value : ℚ) < 3 / 5 * (solve items capacity).ret.value :=
  densityHalf_no_better_factor (3 / 5 : ℚ) (by norm_num)

/-- A witness for `3/5`: at `n = 6` the rule returns `7` and the optimum is `12`, and
`5 · 7 < 3 · 12`. -/
example : (densityHalf (tightItems 6) (2 * 6)).value = 7 ∧
    (solve (tightItems 6) (2 * 6)).ret.value = 12 ∧ 5 * 7 < 3 * 12 := by
  refine ⟨by decide +kernel, solve_tightItems 6, by norm_num⟩

/-- `W = 3`: the prefix is worth `2` and the optimum `3`, so twice the prefix still reaches the
optimum. -/
example : totalValue [⟨1, 2⟩, ⟨3, 3⟩] (greedyPrefix [⟨1, 2⟩, ⟨3, 3⟩] 3) = 2 ∧
    (solve [⟨1, 2⟩, ⟨3, 3⟩] 3).ret.value = 3 ∧ (densityHalf [⟨1, 2⟩, ⟨3, 3⟩] 3).value = 3 ∧
    3 ≤ 2 * 2 := by
  decide +kernel

/-- `W = 4`: twice the prefix equals the optimum `4`. -/
example : totalValue [⟨1, 2⟩, ⟨4, 4⟩] (greedyPrefix [⟨1, 2⟩, ⟨4, 4⟩] 4) = 2 ∧
    (solve [⟨1, 2⟩, ⟨4, 4⟩] 4).ret.value = 4 ∧ (densityHalf [⟨1, 2⟩, ⟨4, 4⟩] 4).value = 4 ∧
    4 ≤ 2 * 2 := by
  decide +kernel

/-- `W = 5`: twice the prefix is below the optimum `5`. -/
example : totalValue [⟨1, 2⟩, ⟨5, 5⟩] (greedyPrefix [⟨1, 2⟩, ⟨5, 5⟩] 5) = 2 ∧
    (solve [⟨1, 2⟩, ⟨5, 5⟩] 5).ret.value = 5 ∧ (densityHalf [⟨1, 2⟩, ⟨5, 5⟩] 5).value = 5 ∧
    2 * 2 < 5 := by
  decide +kernel

/-- The general statement at `W = 5`. -/
example : 2 * totalValue [⟨1, 2⟩, ⟨5, 5⟩] (greedyPrefix [⟨1, 2⟩, ⟨5, 5⟩] 5) <
    (solve [⟨1, 2⟩, ⟨5, 5⟩] 5).ret.value :=
  two_mul_greedyPrefix_lt_solve 5 (by norm_num)

end CSLibExtTest.Algorithms.Lean.Approximation.KnapsackDensityHalfTight
