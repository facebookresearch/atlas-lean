/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PrisonersDilemmaStageGame
public import Mathlib.Tactic.NormNum

/-! Examples for `MathlibExt.GameTheory.PrisonersDilemmaStageGame`. In the prisoner's dilemma
`(T, R, P, S) = (5, 3, 1, 0)` the four payoff cells of each player are read from
`Payoffs.stage` through `EvolutionaryGame.symmetricGame`, defecting strictly dominates cooperating
in a direct instance, mutual defection is a Nash equilibrium and mutual cooperation is not. Two
boundary payoff tables show that the strict hypotheses are needed: with `R = T` mutual cooperation
is also an equilibrium and defecting is not strictly dominant, and with `S = P` there is an
asymmetric equilibrium in which one player cooperates and the other defects. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.PrisonersDilemmaStageGame

open MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame
open MathlibExt.GameTheory.RepeatedPrisonersDilemma

/-- The stage profile in which player `0` plays `x` and player `1` plays `y`
(`true` = cooperate). -/
def prof (x y : Bool) : Fin 2 → Bool := fun i => if i = 0 then x else y

/-- All four payoff cells of `(5, 3, 1, 0)` for player `0`. -/
theorem test_classic_payoff_cells_player0 :
    (symmetricGame Payoffs.classic.stage).payoff 0 (prof true true) = 3 ∧
      (symmetricGame Payoffs.classic.stage).payoff 0 (prof true false) = 0 ∧
      (symmetricGame Payoffs.classic.stage).payoff 0 (prof false true) = 5 ∧
      (symmetricGame Payoffs.classic.stage).payoff 0 (prof false false) = 1 := by
  simp [symmetricGame, Payoffs.stage, Payoffs.classic, prof]

/-- All four payoff cells of `(5, 3, 1, 0)` for player `1`, mirrored. -/
theorem test_classic_payoff_cells_player1 :
    (symmetricGame Payoffs.classic.stage).payoff 1 (prof true true) = 3 ∧
      (symmetricGame Payoffs.classic.stage).payoff 1 (prof true false) = 5 ∧
      (symmetricGame Payoffs.classic.stage).payoff 1 (prof false true) = 0 ∧
      (symmetricGame Payoffs.classic.stage).payoff 1 (prof false false) = 1 := by
  simp [symmetricGame, Payoffs.stage, Payoffs.classic, prof]

/-- Defecting is strictly dominant for each player of `(5, 3, 1, 0)`. -/
theorem test_classic_false_strictlyDominant (i : Fin 2) :
    DominantStrategy.IsStrictlyDominant (symmetricGame Payoffs.classic.stage).payoff i false :=
  Payoffs.classic.isStrictlyDominant_false Payoffs.classic_reward_lt_temptation
    Payoffs.classic_sucker_lt_punishment i

/-- A direct instance of strict dominance: against a cooperating player `1`, player `0` earns `3`
by cooperating and `5` by defecting. -/
theorem test_classic_dominance_witness :
    (symmetricGame Payoffs.classic.stage).payoff 0 (Function.update (prof true true) 0 true) <
      (symmetricGame Payoffs.classic.stage).payoff 0 (Function.update (prof true true) 0 false) :=
  test_classic_false_strictlyDominant 0 (prof true true) true (by decide)

/-- The direct instance evaluated: `3 < 5`. -/
theorem test_classic_dominance_witness_values :
    (symmetricGame Payoffs.classic.stage).payoff 0 (Function.update (prof true true) 0 true) = 3 ∧
      (symmetricGame Payoffs.classic.stage).payoff 0
        (Function.update (prof true true) 0 false) = 5 := by
  constructor <;> simp [symmetricGame, Payoffs.stage, Payoffs.classic, prof]

/-- Mutual defection is a Nash equilibrium of the `(5, 3, 1, 0)` stage game. -/
theorem test_classic_defect_nash : (symmetricGame Payoffs.classic.stage).IsNash fun _ => false :=
  (Payoffs.classic.symmetricGame_stage_isNash_iff Payoffs.classic_reward_lt_temptation
    Payoffs.classic_sucker_lt_punishment _).2 rfl

/-- Mutual cooperation is not a Nash equilibrium of the `(5, 3, 1, 0)` stage game. -/
theorem test_classic_cooperate_not_nash :
    ¬ (symmetricGame Payoffs.classic.stage).IsNash fun _ => true := by
  rw [Payoffs.classic.symmetricGame_stage_isNash_iff Payoffs.classic_reward_lt_temptation
    Payoffs.classic_sucker_lt_punishment]
  intro h
  simpa using congrFun h 0

/-- The asymmetric profiles are not Nash equilibria of the `(5, 3, 1, 0)` stage game. -/
theorem test_classic_asymmetric_not_nash :
    ¬ (symmetricGame Payoffs.classic.stage).IsNash (prof true false) ∧
      ¬ (symmetricGame Payoffs.classic.stage).IsNash (prof false true) := by
  rw [Payoffs.classic.symmetricGame_stage_isNash_iff Payoffs.classic_reward_lt_temptation
    Payoffs.classic_sucker_lt_punishment, Payoffs.classic.symmetricGame_stage_isNash_iff
    Payoffs.classic_reward_lt_temptation Payoffs.classic_sucker_lt_punishment]
  constructor
  · intro h
    simpa [prof] using congrFun h 0
  · intro h
    simpa [prof] using congrFun h 1

/-- Boundary fixture for the hypothesis `R < T`: the payoff table `(3, 3, 1, 0)` with `R = T`.
It is neither a prisoner's dilemma nor an ordinary stag hunt (which has `R > T`); at `R = T`
cooperating against a cooperator is only a weak best response. -/
def boundaryRT : Payoffs :=
  ⟨3, 3, 1, 0⟩

/-- At the boundary `R = T`, mutual cooperation is also a stage equilibrium, so the uniqueness
conclusion fails without `R < T`. -/
theorem test_boundaryRT_cooperate_nash : (symmetricGame boundaryRT.stage).IsNash fun _ => true := by
  rw [symmetricGame_isNash_iff]
  intro t
  cases t <;> norm_num [Payoffs.stage, boundaryRT]

/-- At the boundary `R = T`, defecting is not strictly dominant: against a cooperator it ties. -/
theorem test_boundaryRT_not_strictlyDominant :
    ¬ DominantStrategy.IsStrictlyDominant (symmetricGame boundaryRT.stage).payoff 0 false := by
  intro h
  have := h (prof true true) true (by decide)
  norm_num [symmetricGame, Payoffs.stage, boundaryRT, prof] at this

/-- Boundary fixture for the hypothesis `S < P`: the payoff table `(5, 3, 0, 0)` with `S = P`,
where `R < T` still holds. -/
def boundarySP : Payoffs :=
  ⟨5, 3, 0, 0⟩

/-- At the boundary `S = P`, the asymmetric profile in which player `0` cooperates and player `1`
defects is a stage equilibrium: the cooperator is indifferent between `S` and `P`, and the
defector earns `T > R`. -/
theorem test_boundarySP_asymmetric_nash :
    (symmetricGame boundarySP.stage).IsNash (prof true false) := by
  rw [StrategicGame.isNash_iff_update_le, Fin.forall_fin_two]
  constructor <;> intro t <;> cases t <;>
    norm_num [symmetricGame, Payoffs.stage, boundarySP, prof]

/-- At the boundary `S = P`, the asymmetric equilibrium differs from mutual defection, so the
uniqueness conclusion fails without `S < P`. -/
theorem test_boundarySP_not_unique : prof true false ≠ fun _ => false := by
  intro h
  simpa [prof] using congrFun h 0

/-- At the boundary `S = P`, defecting is not strictly dominant: against a defector it ties. -/
theorem test_boundarySP_not_strictlyDominant :
    ¬ DominantStrategy.IsStrictlyDominant (symmetricGame boundarySP.stage).payoff 0 false := by
  intro h
  have := h (prof false false) true (by decide)
  norm_num [symmetricGame, Payoffs.stage, boundarySP, prof] at this

end MathlibExtTest.GameTheory.PrisonersDilemmaStageGame
