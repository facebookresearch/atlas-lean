/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BradleyTerryTransitivity

/-!
# Tests for the strong stochastic transitivity of Bradley–Terry preferences

* Three responses with rewards `2`, `1` and `0`: the preferences along the chain are `σ 1`, and
  the preference of the first over the last is `σ 2`, at least both; the odds of the first over
  the last are `e²`, the product `e * e` of the odds along the chain.
* Equal rewards give the preference `1/2` both ways, so the total preorder relates two distinct
  responses both ways: it is not antisymmetric.
* The preorder instance gives transitivity directly.
-/

namespace CSLibExtTest.MachineLearning.BradleyTerryTransitivity

open Real Cslib.MachineLearning

/-- Rewards `2`, `1` and `0` for three responses, at a single prompt. -/
def chainReward : Unit × Fin 3 → ℝ := fun p => 2 - (p.2 : ℕ)

example : bradleyTerry chainReward () 0 1 = sigmoid 1 ∧
    bradleyTerry chainReward () 1 2 = sigmoid 1 ∧ bradleyTerry chainReward () 0 2 = sigmoid 2 := by
  simp only [bradleyTerry_eq_sigmoid, chainReward]
  norm_num

-- Strong stochastic transitivity on the chain.
example : max (bradleyTerry chainReward () 0 1) (bradleyTerry chainReward () 1 2) ≤
    bradleyTerry chainReward () 0 2 := by
  have h := bradleyTerry_strong_stochastic_transitivity chainReward ()
  refine h.1 0 1 2 ((h.2.1 0 1).2 ?_) ((h.2.1 1 2).2 ?_) <;> norm_num [chainReward]

-- The odds of the first response over the last are `e²`, the product of the odds along the chain.
example : bradleyTerry chainReward () 0 2 / bradleyTerry chainReward () 2 0 = exp 1 * exp 1 := by
  rw [bradleyTerry_odds_mul chainReward () 0 1 2, bradleyTerry_div_bradleyTerry,
    bradleyTerry_div_bradleyTerry]
  norm_num [chainReward]

-- Equal rewards: the relation holds both ways between two distinct responses.
example : 1 / 2 ≤ bradleyTerry (fun _ : Unit × Bool => (0 : ℝ)) () true false ∧
    1 / 2 ≤ bradleyTerry (fun _ : Unit × Bool => (0 : ℝ)) () false true := by
  have h := (bradleyTerry_strong_stochastic_transitivity (fun _ : Unit × Bool => (0 : ℝ)) ()).2.1
  exact ⟨(h true false).2 le_rfl, (h false true).2 le_rfl⟩

-- The preorder gives transitivity.
example {X Y : Type*} (r : X × Y → ℝ) (x : X) (a b c : Y) (hab : 1 / 2 ≤ bradleyTerry r x a b)
    (hbc : 1 / 2 ≤ bradleyTerry r x b c) : 1 / 2 ≤ bradleyTerry r x a c :=
  have := (bradleyTerry_strong_stochastic_transitivity r x).2.2.1
  IsTrans.trans (r := fun a b => 1 / 2 ≤ bradleyTerry r x a b) a b c hab hbc

end CSLibExtTest.MachineLearning.BradleyTerryTransitivity
