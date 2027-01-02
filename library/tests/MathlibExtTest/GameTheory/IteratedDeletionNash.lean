/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.IteratedDeletionNash
import Mathlib.Tactic

/-! # Tests for iterated strict deletion and mixed Nash equilibria

In the Prisoner's Dilemma, cooperating is strictly dominated by defecting and is deleted in the
first round, so it is not in the iterated-deletion limit, and every mixed Nash equilibrium plays it
with probability `0`. Only defecting survives, so every mixed profile of the restricted game is an
equilibrium of it, and it lifts to a mixed Nash equilibrium of the whole game.

Every hypothesis of the theorems is proved for these examples. -/

namespace MathlibExtTest.GameTheory.IteratedDeletionNash

open Convexity MathlibExt.GameTheory MathlibExt.GameTheory.StrategicGame
  MathlibExt.GameTheory.MixedNashExistence

/-- The payoff of the Prisoner's Dilemma to a player who cooperates (`true`) or defects
(`false`) against the other player's choice. -/
def stage (u v : Bool) : ℝ := if u then (if v then 3 else 0) else (if v then 5 else 1)

/-- The Prisoner's Dilemma with two players. -/
def dilemma : StrategicGame (Fin 2) fun _ => Bool where
  payoff i s := stage (s i) (s (1 - i))
  strategy_nonempty _ := ⟨true⟩

/-- Cooperating is strictly dominated by defecting, so it is deleted in the first round. -/
theorem true_notMem_strictDeletionLimit (i : Fin 2) :
    true ∉ dilemma.strictDeletionLimit i := by
  intro h
  have h1 : true ∈ dilemma.strictDeletionRound 1 i :=
    antitone_nat_of_succ_le dilemma.strictDeletionRound_succ_le
      (show 1 ≤ ∑ j : Fin 2, (Fintype.card Bool - 1) by simp) i h
  refine h1.2 ⟨StdSimplex.single false, fun b hb => trivial, fun σ _ => ?_⟩
  have hne : (1 - i) ≠ i := by fin_cases i <;> decide
  simp only [StdSimplex.weights_single, Finsupp.single_apply, dilemma, Function.update_self,
    Function.update_of_ne hne, Fintype.sum_bool]
  cases σ (1 - i) <;> norm_num [stage]

/-- Every mixed Nash equilibrium of the Prisoner's Dilemma never cooperates. -/
example (σ : Fin 2 → StdSimplex ℝ Bool) (h : IsMixedNash dilemma.payoff σ) (i : Fin 2) :
    (σ i).weights true = 0 := by
  by_contra hw
  exact true_notMem_strictDeletionLimit i (dilemma.mixedSupport_le_strictDeletionLimit h i hw)

/-- Defecting is the only strategy that survives the deletion. -/
theorem eq_false_of_mem_strictDeletionLimit {i : Fin 2} {b : Bool}
    (hb : b ∈ dilemma.strictDeletionLimit i) : b = false := by
  cases b
  · rfl
  · exact absurd hb (true_notMem_strictDeletionLimit i)

/-- Every mixed profile of the game restricted to the surviving strategies is a mixed Nash
equilibrium of the Prisoner's Dilemma, seen in the whole game: each player has one strategy left, so
the profile is an equilibrium of the restriction, and it lifts. -/
example (σ : ∀ j, StdSimplex ℝ (dilemma.strictDeletionLimit j)) :
    IsMixedNash dilemma.payoff (extendMixed σ) := by
  have : ∀ j, Fintype (dilemma.strictDeletionLimit j) := fun j => Fintype.ofFinite _
  refine (dilemma.isMixedNash_extendMixed_iff σ).2 fun i τ => ?_
  have h : τ = σ i := by
    have : Subsingleton (dilemma.strictDeletionLimit i) :=
      ⟨fun a b => Subtype.ext ((eq_false_of_mem_strictDeletionLimit a.2).trans
        (eq_false_of_mem_strictDeletionLimit b.2).symm)⟩
    exact Subsingleton.elim _ _
  rw [h, Function.update_eq_self]

end MathlibExtTest.GameTheory.IteratedDeletionNash
