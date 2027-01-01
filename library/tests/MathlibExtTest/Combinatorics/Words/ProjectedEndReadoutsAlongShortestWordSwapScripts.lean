/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.ProjectedEndReadoutsAlongShortestWordSwapScripts
public meta import MathlibExt.Combinatorics.Words.ProjectedEndReadoutsAlongShortestWordSwapScripts

import Mathlib.Tactic
open ProjectedEnds

example : (debt (Equiv.refl (Fin 3)) (Fin.revPerm (n:=3))).card = 3 := by decide +kernel

example : let p := Equiv.refl (Fin 3); let q := Fin.revPerm (n:=3)
    ¬∃ k, Relation.RelatesInSteps (fun a b => Step a b ∧ direct q a b ∧
      direct (back q) (back a) (back b)) p q k := by
  intro p q h
  exact (twoEnds p q).1.mp h 0 1 2 (by decide) (by decide) (by decide) (by decide)
