/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.BasicUtilityGamePotential
import Mathlib.Tactic

/-!
# Tests for basic utility games

Two players each choose one of two sites, the social value of a set of sites is the number of
its sites, and each player is paid its marginal contribution: $1$ for a site of its own and $0$
for a shared one.

* The game is a basic utility game.
* Some pure Nash equilibrium has the greatest social value of all profiles.
* The profile in which the players choose different sites is a pure Nash equilibrium.

The game is explicit, so every hypothesis of the theorems is proved; no hypothesis is assumed.
-/

namespace CSLibExtTest.GameTheory.BasicUtilityGamePotential

open Finset Cslib.GameTheory MathlibExt.GameTheory

-- The number of distinct sites chosen by a set of players.
private def sitesOf (s : ∀ _ : Fin 2, {a : Fin 2 // a ∈ (univ : Finset (Fin 2))})
    (P : Finset (Fin 2)) : ℕ :=
  (P.image fun j => (s j).val).card

-- Two players, two sites, social value the number of sites, payoffs the marginal contributions.
private def game : UtilityGame (Fin 2) (Fin 2) where
  actions _ := univ
  toStrategicGame :=
    { payoff := fun i s => (sitesOf s univ : ℝ) - (sitesOf s (univ.erase i) : ℝ)
      strategy_nonempty := fun _ => ⟨⟨0, mem_univ _⟩⟩ }
  socialValue X := X.card

-- The number of elements of a finite set has diminishing returns.
private theorem card_isSubmodular {B : Type*} [DecidableEq B] :
    Cslib.Algorithms.Lean.MaxNTimesCoverage.IsSubmodular fun X : Finset B => (X.card : ℝ) := by
  intro S T x hST hxT
  have hxS : x ∉ S := fun h => hxT (hST h)
  simp only [card_insert_of_notMem hxS, card_insert_of_notMem hxT]
  push_cast
  linarith

private theorem isBasic : game.IsBasic := by
  refine ⟨⟨?_, fun s => ?_, fun s i => le_of_eq rfl⟩, fun s i => rfl⟩
  · have h : game.availableValue = fun X => (X.card : ℝ) := by
      funext X
      simp only [UtilityGame.availableValue, game]
      exact congrArg _ (card_map _)
    rw [h]
    exact card_isSubmodular
  · -- each set of other players chooses exactly one site, and at most two sites are chosen
    have h1 : ∀ i : Fin 2, sitesOf s (univ.erase i) = 1 := by
      intro i
      fin_cases i <;> rfl
    have h2 : sitesOf s univ ≤ 2 := by
      unfold sitesOf
      exact (card_image_le).trans (by simp)
    change ∑ i, ((sitesOf s univ : ℝ) - (sitesOf s (univ.erase i) : ℝ)) ≤
      ((univ.image fun i => (s i).val).card : ℝ)
    rw [Fin.sum_univ_two, h1 0, h1 1]
    change _ ≤ ((sitesOf s univ : ℕ) : ℝ)
    have h2' : (sitesOf s univ : ℝ) ≤ 2 := by exact_mod_cast h2
    push_cast
    linarith

example : ∃ s : game.Profile, game.toStrategicGame.IsNash s ∧
    ∀ t, game.profileValue t ≤ game.profileValue s :=
  isBasic.exists_isNash_forall_le

-- The players choose different sites.
private def apart : game.Profile := fun i => ⟨i, mem_univ _⟩

example : game.toStrategicGame.IsNash apart := by
  refine isBasic.isNash_of_forall_le fun t => ?_
  have h : (game.chosen apart).card = 2 := by decide
  change ((game.chosen t).card : ℝ) ≤ ((game.chosen apart).card : ℝ)
  rw [h]
  exact_mod_cast (card_le_univ _).trans (by simp)

end CSLibExtTest.GameTheory.BasicUtilityGamePotential
