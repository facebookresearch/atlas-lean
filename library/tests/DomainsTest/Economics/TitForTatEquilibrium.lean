/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.TitForTatEquilibrium
import Mathlib.Tactic.NormNum

open Domains.Biology.Ecology.IteratedGameMeanDistribution
open Domains.Biology.Ecology.IndirectInvasionsRepeatedPrisonersDilemma (tft)
open MathlibExt.GameTheory.EvolutionaryGame
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted (payoffX)

-- A player using an arbitrary behavioural strategy cannot improve against tit-for-tat at one half.
example (σ : Strategy) : discountedDist σ tft (1 / 2) ⬝ᵥ payoffX 6 0 8 2 ≤
    discountedDist tft tft (1 / 2) ⬝ᵥ payoffX 6 0 8 2 := by
  let : Nonempty Strategy := ⟨tft⟩
  exact (symmetricGame_isNash_iff _ _).1
    (Domains.Economics.TitForTatEquilibrium.titForTat_isNash (by norm_num) (by norm_num)) σ
