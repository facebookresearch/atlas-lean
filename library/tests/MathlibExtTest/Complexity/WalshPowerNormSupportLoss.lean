/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshPowerNormSupportLoss
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (f : BoolCube n → ℝ) (hf : f ≠ 0)
    (h : 1 < (univ.filter fun S => 0 < |boolFourierCoeff n f S|).card) :
    let A := univ.filter fun S => 0 < |boolFourierCoeff n f S|
    let L := fun t : ℝ => (∑ S∈A, |boolFourierCoeff n f S|^t)^(1/t)
    L 2 < L 1 := by
  obtain ⟨_,_,_,_,_,le,_,eq⟩ := walsh_power_norm_support_loss f hf 1 2 (by norm_num) (by norm_num)
  exact lt_of_le_of_ne le (fun he => (ne_of_gt h) (eq.mp he))
