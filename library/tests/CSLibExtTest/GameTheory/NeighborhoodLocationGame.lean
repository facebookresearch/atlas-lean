/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.NeighborhoodLocationGame
import Mathlib.Tactic

/-!
# Tests for the closed-neighborhood location game

Write $V(s)$ for the social value of a profile $s$.

* On the star with $9$ leaves and $9$ lone vertices with $10$ players, all players at the hub form
  a pure Nash equilibrium of social value $10$, and the spread profile has social value $19$.
* For $\varepsilon = 1/2$ some star game has $(2 - \varepsilon) V(s) < V(o)$ at an equilibrium
  $s$.
* The location game on the star with $2$ leaves and $2$ lone vertices with $3$ players is a
  monotone valid utility game.

The games are explicit, so every hypothesis of the theorems is proved; no hypothesis is assumed.
-/

namespace CSLibExtTest.GameTheory.NeighborhoodLocationGame

open Cslib.GameTheory Cslib.GameTheory.NeighborhoodLocation

example : (game (starGraph 9) (ι := Fin 10)).toStrategicGame.IsNash (atHub 9) ∧
    (game (starGraph 9) (ι := Fin 10)).profileValue (atHub 9) = 10 ∧
    (game (starGraph 9) (ι := Fin 10)).profileValue (spread 9) = 19 := by
  refine ⟨isNash_atHub 9, ?_, ?_⟩
  · rw [profileValue_atHub]
    norm_num
  · rw [profileValue_spread]
    norm_num

example : ∃ m : ℕ, (game (starGraph m) (ι := Fin (m + 1))).toStrategicGame.IsNash (atHub m) ∧
    0 < (game (starGraph m) (ι := Fin (m + 1))).profileValue (atHub m) ∧
    (2 - 1 / 2) * (game (starGraph m) (ι := Fin (m + 1))).profileValue (atHub m) <
      (game (starGraph m) (ι := Fin (m + 1))).profileValue (spread m) :=
  exists_two_sub_mul_lt (by norm_num)

example : (game (starGraph 2) (ι := Fin 3)).IsMonotone ∧
    (game (starGraph 2) (ι := Fin 3)).IsValid :=
  ⟨isMonotone _, isValid _⟩

end CSLibExtTest.GameTheory.NeighborhoodLocationGame
