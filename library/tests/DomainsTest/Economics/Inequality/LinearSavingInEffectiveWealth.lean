/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Inequality.LinearSavingInEffectiveWealth
import Mathlib.Tactic

/-!
# Tests for linear saving in effective wealth

For the wage $w = 1$, the return $r = 2$, the discount rate $\rho = 1$ and $\sigma = 1$, so that
$g = (r - \rho)/\sigma = 1 < r$, the plan with assets $(e^t - 1)/2$ and consumption equal to
effective wealth $e^t/2$ meets the hypotheses of the theorem. So it satisfies the Euler equation
with consumption growing at the rate $1$, the natural debt limit $a_t \ge -1/2$, and the
transversality condition.
-/

namespace DomainsTest.Economics.Inequality.LinearSavingInEffectiveWealth

open Filter Topology WantedExt.Economics.TaskBasedEconomy
open Domains.Economics.Inequality.LinearSavingInEffectiveWealth

/-- The plan for `w = 1`, `r = 2` and `g = 1`: assets `(e^t - 1) / 2` and consumption `r - g = 1`
times effective wealth. -/
noncomputable def plan : HouseholdPolicy where
  assets t := 1 / 2 * (Real.exp (1 * t) - 1)
  consumption t := (2 - 1) * (1 / 2 * (Real.exp (1 * t) - 1) + 1 / 2)

/-- Effective wealth is `e^t / 2`. -/
example (t : ℝ) (ht : 0 ≤ t) : effectiveWealth 1 2 plan t = 1 / 2 * Real.exp (1 * t) :=
  (linearSaving_conditions (w := 1) (r := 2) (ρ := 1) (σ := 1) (g := 1) one_pos two_pos one_pos
    (by norm_num) (by norm_num) plan (fun _ _ => rfl) (fun _ _ => rfl)).1 t ht

/-- Consumption grows at the rate `(r - ρ) / σ = 1`. -/
example (t : ℝ) (ht : 0 < t) : HasDerivAt plan.consumption ((2 - 1) / 1 * plan.consumption t) t :=
  (linearSaving_conditions (w := 1) (r := 2) (ρ := 1) (σ := 1) (g := 1) one_pos two_pos one_pos
    (by norm_num) (by norm_num) plan (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2.2.2.1 t ht

/-- Assets never fall below the natural debt limit `-w / r = -1 / 2`. -/
example (t : ℝ) (ht : 0 ≤ t) : -1 / 2 ≤ plan.assets t :=
  (linearSaving_conditions (w := 1) (r := 2) (ρ := 1) (σ := 1) (g := 1) one_pos two_pos one_pos
    (by norm_num) (by norm_num) plan (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2.1 t ht

/-- The transversality condition holds. -/
example : Tendsto (fun t => Real.exp (-1 * t) * plan.consumption t ^ (-1 : ℝ) *
    effectiveWealth 1 2 plan t) atTop (𝓝 0) :=
  (linearSaving_conditions (w := 1) (r := 2) (ρ := 1) (σ := 1) (g := 1) one_pos two_pos one_pos
    (by norm_num) (by norm_num) plan (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2.2.2.2

end DomainsTest.Economics.Inequality.LinearSavingInEffectiveWealth
