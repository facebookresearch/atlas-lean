/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.RelationalEmployment
import Mathlib.Tactic.NormNum

/-!
# Tests for self-enforcing relational employment contracts

A two-action example: values `Q_L = 2`, `Q_H = 4`, `P_L = 0`, `P_H = 1`, interest rate `r = 1/2`,
and an action `true` that costs `1/2` and gives `Q_H` with probability `1/2` (the action `false`
costs nothing and gives the low values). Under the contract the upstream party takes `true`, so
`S_RE = 5/2`.

* With the downstream party keeping the asset after reneging (`S_SE = S_SO = 2` under the action
  `false`), the bonuses `b_{Hj} = 1`, `b_{Lj} = 0` have spread `1 = (5/2 - 2) / (1/2)`: the salary
  `0` makes the contract self-enforcing, as the theorem says some salary does, and bonuses with
  spread `2` admit no salary.
* With the asset sold after reneging, at the price `1`, and spot outsourcing under the action
  `true` (`S_SO = 5/2`), only constant bonuses admit a salary.
-/

@[expose] public section

open Domains.Economics.RelationalEmployment

namespace DomainsTest.Economics.RelationalEmployment

/-- The two-action example. -/
noncomputable def toy : Model Bool where
  QL := 2
  QH := 4
  PL := 0
  PH := 1
  r := 1 / 2
  c a := if a then 1 / 2 else 0
  q a := if a then 1 / 2 else 0
  p _ := 0

/-- The bonus `1` on a high downstream value and `0` on a low one. -/
noncomputable def bonusOne : Level → Level → ℝ
  | .high, _ => 1
  | .low, _ => 0

/-- The bonus `2` on a high downstream value and `0` on a low one. -/
noncomputable def bonusTwo : Level → Level → ℝ
  | .high, _ => 2
  | .low, _ => 0

/-- The salary `0` makes the contract with the bonuses `bonusOne` self-enforcing, checked from the
definition. -/
example : toy.SelfEnforcing bonusOne false true .keep 0 0 := by
  intro i j
  cases i <;> cases j <;>
    norm_num [toy, bonusOne, Model.dSE, Model.uSE, Model.dRE, Model.uRE, Model.prob]

/-- Some salary makes the contract with the bonuses `bonusOne` self-enforcing, by the theorem. -/
example : ∃ s, toy.SelfEnforcing bonusOne false true .keep 0 s := by
  rw [exists_salary_selfEnforcing_iff toy (by norm_num [toy]) bonusOne false true .keep
    (by norm_num [Model.IsEfficient, Model.sSO, Model.sSE, toy]) 0]
  norm_num [bMax, bMin, bonusOne, Model.sRE, Model.sSE, Model.sSO, toy]

/-- No salary makes the contract with the bonuses `bonusTwo` self-enforcing. -/
example : ¬ ∃ s, toy.SelfEnforcing bonusTwo false true .keep 0 s := by
  rw [exists_salary_selfEnforcing_iff toy (by norm_num [toy]) bonusTwo false true .keep
    (by norm_num [Model.IsEfficient, Model.sSO, Model.sSE, toy]) 0]
  norm_num [bMax, bMin, bonusTwo, Model.sRE, Model.sSE, Model.sSO, toy]

/-- When the asset is sold after reneging and spot outsourcing gives the relational surplus,
constant bonuses admit a salary. -/
example : ∃ s, toy.SelfEnforcing (fun _ _ => 1) true true .sell 1 s := by
  rw [exists_salary_selfEnforcing_iff toy (by norm_num [toy]) _ true true .sell
    (by norm_num [Model.IsEfficient, Model.sSO, Model.sSE, toy]) 1]
  norm_num [bMax, bMin, Model.sRE, Model.sSE, Model.sSO, toy]

/-- When the asset is sold after reneging and spot outsourcing gives the relational surplus, the
bonuses `bonusOne` admit no salary. -/
example : ¬ ∃ s, toy.SelfEnforcing bonusOne true true .sell 1 s := by
  rw [exists_salary_selfEnforcing_iff toy (by norm_num [toy]) bonusOne true true .sell
    (by norm_num [Model.IsEfficient, Model.sSO, Model.sSE, toy]) 1]
  norm_num [bMax, bMin, bonusOne, Model.sRE, Model.sSE, Model.sSO, toy]

end DomainsTest.Economics.RelationalEmployment
