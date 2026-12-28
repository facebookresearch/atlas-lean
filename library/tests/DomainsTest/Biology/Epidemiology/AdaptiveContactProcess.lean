/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Epidemiology.AdaptiveContactProcess

/-!
# Two-vertex tests for contact processes with vertex updates

The only infected vertex can transmit but cannot update in the adaptive model. Its susceptible
neighbour can update. Recovery stops both clocks in that model but not the non-adaptive updates.
-/

open Domains.Biology.Epidemiology.AdaptiveContactProcess

namespace DomainsTest.Biology.Epidemiology.AdaptiveContactProcess

private def start : State 2 := ⟨⊤, {0}, {0}, le_rfl⟩

variable (p : Parameters 2)

example : rate p true (.infect 0 1) start = p.lam ∧ rate p true (.infect 1 0) start = 0 := by
  simp [rate, start]

example : (∑ s, rate p true (.update 0 s) start) = 0 ∧
    (∑ s, rate p true (.update 1 s) start) = p.kappa := by
  simp [sum_update_rate, canUpdate, start]

example : ¬ (successor (.update 1 ∅) start).graph.Adj 0 1 := by
  simp [successor, rewire]

example : (successor (.recover 0) (successor (.infect 0 1) start)).ever = {0, 1} := by
  rw [ever_recover]
  simp [successor, start, Set.pair_comm]

example : let x := successor (.recover 0) start
    jump p true x = PMF.pure x ∧ (∑ s, rate p false (.update 0 s) x) = p.kappa := by
  refine ⟨jump_eq_pure_of_infected_eq_empty p _ ?_, ?_⟩
  · simp [successor, start]
  · simp [sum_update_rate, canUpdate]

end DomainsTest.Biology.Epidemiology.AdaptiveContactProcess
