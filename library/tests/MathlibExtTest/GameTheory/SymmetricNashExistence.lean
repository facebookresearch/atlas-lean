/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SymmetricNashExistence

/-! # Tests for Nash's symmetric equilibrium theorem

* Rock–paper–scissors as a symmetric bimatrix game has a symmetric Nash equilibrium.
* A three-player game whose payoff to each player depends only on the number of players choosing
  each action is player-symmetric, so it has a symmetric mixed Nash equilibrium.
-/

namespace MathlibExtTest.GameTheory.SymmetricNashExistence

open Convexity
open MathlibExt.GameTheory
open MathlibExt.GameTheory.SymmetricNashExistence

-- Rock–paper–scissors.
example : ∃ x : StdSimplex ℝ (Fin 3),
    LemkeHowsonWanted.IsSymmetricBimatrixNash
      (fun i j : Fin 3 => if i = j then 0 else if j = i + 1 then -1 else 1) x :=
  (exists_isSymmetricMixedNash (ι := Fin 1)).2 _

-- Three players choose `true` or `false`; each player's payoff is the number of players who chose
-- the same action as it.
private def crowd : StrategicGame (Fin 3) fun _ ↦ Bool where
  payoff i s := ((Finset.univ.filter fun j => s j = s i).card : ℝ)
  strategy_nonempty _ := inferInstance

private theorem crowd_isPlayerSymmetric : crowd.IsPlayerSymmetric := by
  intro π s i
  simp only [crowd, Function.comp_apply]
  congr 1
  exact Finset.card_bij (fun j _ => π j) (by simp) (fun _ _ _ _ h => π.injective h)
    (fun j hj => ⟨π.symm j, by simpa using hj, by simp⟩)

example : ∃ σ : Fin 3 → StdSimplex ℝ Bool, crowd.IsSymmetricMixedNash σ :=
  (exists_isSymmetricMixedNash (X := Bool)).1 crowd crowd_isPlayerSymmetric

end MathlibExtTest.GameTheory.SymmetricNashExistence
