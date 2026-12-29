/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.NonemptyParseFrontierSurvivalCalibration
public meta import CSLibExt.Computability.Languages.NonemptyParseFrontierSurvivalCalibration

import Mathlib.Tactic
open SurvivorParse Finset
private def routes : Fin 3 → Finset (Fin 4) := ![{0,1},{0,2},{3}]
example : mass (fun _ : Fin 4 => (1/2:ℚ)) (routes 0 ∩ routes 1)=1/2 := by
  rw [show routes 0 ∩ routes 1 = {0} by decide]; simp [mass]
example : Disjoint (routes 0) (routes 2) := by decide
