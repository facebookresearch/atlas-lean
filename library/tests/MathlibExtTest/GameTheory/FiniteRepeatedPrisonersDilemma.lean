/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FiniteRepeatedPrisonersDilemma
import Mathlib.Tactic.NormNum

/-! Examples for `MathlibExt.GameTheory.FiniteRepeatedPrisonersDilemma`, on the canonical stage game
`EvolutionaryGame.symmetricGame Payoffs.classic.stage` with `Fin 2` players and payoffs
`(T, R, P, S) = (5, 3, 1, 0)`: always defecting is subgame perfect; finite grim trigger and always
cooperating are not, for any positive horizon; a subgame-perfect equilibrium defects after a
history of mutual cooperation and after a mixed-action last-round history; and with horizon zero
even always cooperating is subgame perfect. -/

@[expose] public section

namespace MathlibExtTest.GameTheory.FiniteRepeatedPrisonersDilemma

open MathlibExt.GameTheory MathlibExt.GameTheory.EvolutionaryGame
open MathlibExt.GameTheory.FiniteRepetition MathlibExt.GameTheory.RepeatedPrisonersDilemma

/-- The public histories of the two-player game on `Fin 2` with actions `Bool`. -/
abbrev H2 : Type := History fun _ : Fin 2 => Bool

/-- The stage profile in which player `0` plays `x` and player `1` plays `y`. -/
def prof (x y : Bool) : Fin 2 → Bool := fun i => if i = 0 then x else y

/-- Finite grim trigger: cooperate as long as every past round was mutual cooperation. -/
def grim : Profile fun _ : Fin 2 => Bool :=
  fun _ h => h.all fun a => a 0 && a 1

/-- Always cooperate. -/
def alwaysCooperate : Profile fun _ : Fin 2 => Bool :=
  fun _ _ => true

/-- Always defect is subgame perfect in the three-round `(5, 3, 1, 0)` dilemma. -/
theorem test_alwaysDefect_spe_three :
    IsSubgamePerfect (symmetricGame Payoffs.classic.stage) 3 (fun _ _ => false) :=
  (Payoffs.classic_isSubgamePerfect_iff 3 _).2 fun _ _ _ => rfl

/-- Always defect earns `3 * P = 3` over three rounds in the whole game. -/
theorem test_alwaysDefect_payoff_three :
    (subgame (symmetricGame Payoffs.classic.stage) 3 []).payoff 0 (fun _ _ => false) = 3 := by
  simp [subgame, contPayoff_succ, pastPayoff, play, symmetricGame, Payoffs.stage, Payoffs.classic]
  norm_num

/-- Finite grim trigger is not subgame perfect for any positive horizon: it cooperates at the
initial history. -/
theorem test_grim_not_spe (N : ℕ) (hN : 0 < N) :
    ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) N grim := by
  intro h
  have := Payoffs.classic_defects_of_isSubgamePerfect h (h := []) hN 0
  simp [grim] at this

/-- Always cooperating is not subgame perfect for any positive horizon. -/
theorem test_alwaysCooperate_not_spe (N : ℕ) (hN : 0 < N) :
    ¬ IsSubgamePerfect (symmetricGame Payoffs.classic.stage) N alwaysCooperate := by
  intro h
  have := Payoffs.classic_defects_of_isSubgamePerfect h (h := []) hN 1
  simp [alwaysCooperate] at this

/-- Zero-horizon boundary: with no rounds, always cooperating is subgame perfect. -/
theorem test_alwaysCooperate_spe_zero :
    IsSubgamePerfect (symmetricGame Payoffs.classic.stage) 0 alwaysCooperate :=
  Payoffs.finite_isSubgamePerfect_zero _ _

/-- A history of two rounds of mutual cooperation. -/
def cleanHistory : H2 :=
  [prof true true, prof true true]

/-- After two rounds of mutual cooperation in a five-round game, every subgame-perfect
equilibrium defects. -/
theorem test_spe_defects_after_cooperation (σ : Profile fun _ : Fin 2 => Bool)
    (hσ : IsSubgamePerfect (symmetricGame Payoffs.classic.stage) 5 σ) (i : Fin 2) :
    σ i cleanHistory = false :=
  Payoffs.classic_defects_of_isSubgamePerfect hσ (by decide) i

/-- A four-round history with one exploitation in each direction, most recent first. -/
def dirtyHistory : H2 :=
  [prof true false, prof false true, prof true true, prof false false]

/-- Last round after the dirty history of a five-round game: Nash equilibrium of the subgame
means both players defect there. -/
theorem test_lastRound_dirty (σ : Profile fun _ : Fin 2 => Bool) :
    (subgame (symmetricGame Payoffs.classic.stage) 5 dirtyHistory).IsNash σ ↔
      ∀ i, σ i dirtyHistory = false :=
  Payoffs.classic.finite_subgame_isNash_iff_of_length_succ Payoffs.classic_reward_lt_temptation
    Payoffs.classic_sucker_lt_punishment (by decide) σ

/-- Cumulative payoff of always defecting after `dirtyHistory` in a five-round game: both players
have realized past payoff `0 + 5 + 3 + 1 = 9` plus last-round punishment `1`. -/
theorem test_dirtyHistory_payoff_both :
    (subgame (symmetricGame Payoffs.classic.stage) 5 dirtyHistory).payoff 0 (fun _ _ => false) =
        10 ∧
      (subgame (symmetricGame Payoffs.classic.stage) 5 dirtyHistory).payoff 1
          (fun _ _ => false) = 10 := by
  constructor <;>
    (simp [subgame, contPayoff_succ, pastPayoff, play, symmetricGame, Payoffs.stage,
      Payoffs.classic, dirtyHistory, prof]; norm_num)

/-- Grim trigger is not a Nash equilibrium of the last-round subgame after a history of mutual
cooperation in a three-round game. -/
theorem test_grim_lastRound_not_nash :
    ¬ (subgame (symmetricGame Payoffs.classic.stage) 3 cleanHistory).IsNash grim := by
  rw [Payoffs.classic.finite_subgame_isNash_iff_of_length_succ Payoffs.classic_reward_lt_temptation
    Payoffs.classic_sucker_lt_punishment (by decide)]
  intro h
  have := h 0
  simp [grim, cleanHistory, prof] at this

end MathlibExtTest.GameTheory.FiniteRepeatedPrisonersDilemma
