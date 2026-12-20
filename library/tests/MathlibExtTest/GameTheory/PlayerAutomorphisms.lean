/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.PlayerAutomorphisms
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory
open MixedNashExistence StrategicGame

namespace MathlibExtTest.GameTheory.PlayerAutomorphisms

private def contest : StrategicGame (Fin 2) (fun _ => Fin 2) where
  payoff i s := if s i = s (1 - i) then 0 else if s i = 0 then 4 else 2
  strategy_nonempty _ := inferInstance

private abbrev swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem swap_ok : contest.IsPlayerAutomorphism swap := by
  intro i s; fin_cases i <;> simp [swap, contest, Function.comp_apply]

private theorem transitive (i j : Fin 2) :
    ∃ e : Equiv.Perm (Fin 2), contest.IsPlayerAutomorphism e ∧ e i = j := by
  by_cases h : i = j
  · exact ⟨Equiv.refl _, fun _ _ => rfl, h⟩
  · exact ⟨swap, swap_ok, by fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide⟩

example (x : StdSimplex ℝ (Fin 2)) (a : Fin 2) :
    pureExpectedPayoff contest.payoff (fun _ => x) 0 a =
      pureExpectedPayoff contest.payoff (fun _ => x) 1 a :=
  common_opponents_of_transitive transitive 0 1 a x

private noncomputable def threeQuarters : StdSimplex ℝ (Fin 2) :=
  StdSimplex.duple 0 1 (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)

private noncomputable def profile : Fin 2 → StdSimplex ℝ (Fin 2) := ![.single 1, threeQuarters]

private theorem sum_profiles (f : (Fin 2 → Fin 2) → ℝ) : ∑ s, f s = ∑ a, ∑ b, f ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]; rfl

-- The original roles have different lotteries. A transported deviation must update the new index.
example : expectedPayoff contest.payoff (profile ∘ swap.symm) 1 = 3 / 2 ∧
    expectedPayoff contest.payoff (Function.update (profile ∘ swap.symm) 1 (.single 0)) 1 = 1 := by
  have h := isPlayerAutomorphism_iff_mixed.mp swap_ok profile 0
  have h' := swap_ok.deviation_payoff profile 0 (.single 0)
  rw [show swap 0 = 1 from Equiv.swap_apply_left ..] at h h'
  rw [h, h']; norm_num [expectedPayoff, sum_profiles, Fin.sum_univ_two, Fin.prod_univ_two,
    profile, contest, threeQuarters, StdSimplex.weights_duple, StdSimplex.weights_single,
    Function.update, Finsupp.single_apply]

-- A three-cycle is not its inverse: the action at index zero moves forward to index one.
private def tagged : StrategicGame (Fin 3) (fun _ => Bool) where
  payoff i s := if s i then 7 else -2
  strategy_nonempty _ := inferInstance

example : let e : Equiv.Perm (Fin 3) := Equiv.addRight 1
    let s := fun j : Fin 3 => decide (j = 0)
    tagged.IsPlayerAutomorphism e ∧ tagged.payoff 1 (s ∘ e.symm) = 7 ∧
      tagged.payoff 1 (s ∘ e) = -2 := by
  intro e s
  refine ⟨fun i a => ?_, ?_, ?_⟩
  · simp [tagged, Function.comp_apply]
  · norm_num [s, e, tagged, Function.comp_apply, Equiv.addRight_symm_apply]
  · norm_num [s, e, tagged, Function.comp_apply, Equiv.coe_addRight]

-- No fixed reference player is needed to state payoff preservation on an empty player set.
example (G : StrategicGame (Fin 0) (fun _ => Bool)) (π : Equiv.Perm (Fin 0)) :
    G.IsPlayerAutomorphism π := fun i => Fin.elim0 i

#print axioms MathlibExt.GameTheory.StrategicGame.common_opponents_of_transitive
#print axioms MathlibExt.GameTheory.StrategicGame.IsPlayerAutomorphism.best_replies_and_nash
#print axioms MathlibExt.GameTheory.StrategicGame.exists_transitive_not_playerSymmetric

end MathlibExtTest.GameTheory.PlayerAutomorphisms
