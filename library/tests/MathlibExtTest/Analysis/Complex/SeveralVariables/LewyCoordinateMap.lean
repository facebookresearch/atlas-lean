/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SeveralVariables.LewyCoordinateMap
import Mathlib.Tactic.NormNum

/-! # Examples in Lewy coordinates -/

open Complex MathlibExt.SeveralComplexVariables

-- In dimension two the last coordinate -1 maps to zero and the first is halved.
example : lewyCoordinateMap 0 (fun _ => 6, -1) = (fun _ => 3, 0) := by
  apply Prod.ext
  · funext j
    change (6 : ℂ) / (1 - -1) = 3
    norm_num
  · change I * (1 + -1) / (1 - -1) = 0
    simp

-- Both horizontal coordinates survive a round trip outside the unit disk.
example :
    let Z : (Fin 2 → ℂ) × ℂ := (fun j => if j = 0 then I else 4, 2)
    (lewyCoordinateMap 1 Z).2 ≠ -I ∧ (lewyCoordinateMap 1).symm (lewyCoordinateMap 1 Z) = Z := by
  intro Z
  exact lewyCoordinateMap_left_inv Z (by norm_num [Z])

example :
    let z : (Fin 1 → ℂ) × ℂ := (fun _ => -3, 0)
    ((lewyCoordinateMap 0).symm z).2 ≠ 1 ∧
      lewyCoordinateMap 0 ((lewyCoordinateMap 0).symm z) = z := by
  intro z
  exact lewyCoordinateMap_right_inv z (by simp [z, I_ne_zero])

-- Neither pole belongs to the corresponding domain.
example : (fun _ => 0, (1 : ℂ)) ∉ (lewyCoordinateMap 0).source ∧
    (fun _ => 0, -I) ∉ (lewyCoordinateMap 0).target :=
  ⟨fun h => h rfl, fun h => h rfl⟩
