/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.MulticlassLeaders
import Mathlib.Tactic

open Cslib.MachineLearning.MulticlassLeaders Finset

private def advice : Fin 4 → Fin 3 := ![0, 0, 1, 2]

private noncomputable def minimumMass (k : ℕ) : ℝ :=
  let x := (k : ℝ) / 4
  if 0 < x then max 0 (1 + Real.log x / Real.log 4) else 0

private theorem min12 : minimumMass 1 = 0 ∧ minimumMass 2 = 1/2 := by
  have a : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · norm_num [minimumMass, Real.log_div, hp.ne', a]
  · unfold minimumMass; norm_num [Real.log_div, a]; field_simp; norm_num

private theorem masses (j : Fin 3) : probability univ advice j =
    minimumMass (univ.filter fun e => advice e = j).card +
      (1 - (minimumMass 2 + minimumMass 1 + minimumMass 1)) / 3 := by
  have a0 : (univ.filter fun e => advice e = 0).card = 2 := by decide
  have a1 : (univ.filter fun e => advice e = 1).card = 1 := by decide
  have a2 : (univ.filter fun e => advice e = 2).card = 1 := by decide
  unfold probability; simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three]
  change minimumMass _ + _ = _; unfold minimumMass; rw [a0, a1, a2]

-- The heavier vote uses two of four experts. The two smaller votes receive different
-- masses than they would under uniform sampling of a surviving expert.
example : probability univ advice 0 = 2/3 ∧ probability univ advice 1 = 1/6 ∧
    probability univ advice 2 = 1/6 := by
  have a0 : (univ.filter fun e => advice e = 0).card = 2 := by decide
  have a1 : (univ.filter fun e => advice e = 1).card = 1 := by decide
  have a2 : (univ.filter fun e => advice e = 2).card = 1 := by decide
  norm_num [masses, a0, a1, a2, min12.1, min12.2]

-- Two minority outcomes are consistent with the same expert (index two); the upper
-- bound for the complete two-round sequence is one expected mistake.
example : expected univ [(advice, 1), (advice, 1)] ≤ 1 := by
  have h := expected_le_log_four (univ : Finset (Fin 4)) [(advice, 1), (advice, 1)]
    ⟨2, mem_univ _, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hr
      subst r; decide⟩
  simpa [Real.logb, (Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne'] using h
