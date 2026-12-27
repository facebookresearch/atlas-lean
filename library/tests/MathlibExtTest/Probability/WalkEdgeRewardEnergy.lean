/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkEdgeRewardEnergy
import Mathlib.Tactic

/-! # A second-moment identity for backward edge-reward recursions on finite walks

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27,
p. 68. Vadhan describes transition rows and uses variance to control sampling. The recursion
identity and the zero-energy criterion are derived here. -/

open MathlibExt.Probability.WalkEdgeRewardEnergy Finset
namespace WalkEdgeRewardEnergyTest
-- A fair transition earns two on true and zero on false. Its mean is one and the
-- innovation variance is one even though the terminal payoff itself is zero.
private noncomputable def P (_ : ℕ) (_ _ : Bool) : ℝ := 1/2
private def r (_ : ℕ) (_ j : Bool) : ℝ := if j then 2 else 0
example : moments P r (fun _ ↦ 0) 1 false=(1,2) ∧ energy P r (fun _ ↦ 0) 1 false=1 := by
  norm_num [moments,energy,P,r,Fintype.sum_bool]
end WalkEdgeRewardEnergyTest
