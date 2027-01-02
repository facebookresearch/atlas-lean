/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.InfluenceWeightedOutput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One sector with a unit expenditure index of one

With labor share one half and no shock, take the wage to be one and the
goods price to be four. The household and the sector each buy a quarter
of a unit. The utility constant four makes the price index one.
-/

namespace DomainsTest.Economics.InputOutput.InfluenceWeightedOutput

open Domains.Economics.InputOutput.CobbDouglasEconomy MeasureTheory Real

private noncomputable def economy : Economy Unit where
  α := 1 / 2
  α_pos := by norm_num
  α_lt_one := by norm_num
  W := fun _ _ => 1
  W_nonneg := fun _ _ => zero_le_one
  rowSum_eq_one := fun _ => by simp
  F := fun _ => Measure.dirac 0
  isProbabilityMeasure_F := fun _ => inferInstance
  A := 4
  A_pos := by norm_num

private theorem equilibrium :
    economy.IsCompetitiveEquilibrium 0 (fun _ => 4) 1 (fun _ => 1 / 4) (fun _ => 1)
      (fun _ => 1 / 2) (fun _ _ => 1 / 4) := by
  have output (l : ℝ) (y : Unit → ℝ) :
      economy.output 0 () l y = √l * √(y ()) := by
    simp [Economy.output, economy, sqrt_eq_rpow]
    norm_num
  have quarter : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have profit : economy.profit 0 (fun _ => 4) 1 () 1 (fun _ => 1 / 4) = 0 := by
    norm_num [Economy.profit, output, quarter]
  refine ⟨⟨⟨fun _ => by norm_num, ?_⟩, fun b hb => ?_⟩, fun i => ⟨⟨zero_le_one,
    fun _ => by norm_num, fun l y hl hy => ?_⟩, ?_⟩, fun i => ?_, by simp⟩
  · norm_num [dotProduct, profit]
  · have hb' := hb.2
    norm_num [dotProduct, profit] at hb'
    norm_num [Economy.utility, MathlibExt.Economics.Producer.cobbDouglas, economy]
    linarith
  · cases i
    rw [profit]
    simp [Economy.profit, output]
    nlinarith [sq_nonneg (√l - 2 * √(y ())), sq_sqrt hl, sq_sqrt (hy ())]
  · cases i
    norm_num [output, quarter]
  · norm_num

example : economy.influenceVector () = 1 := by
  have shares := (Economy.influenceWeightedOutput equilibrium (by intro; norm_num)
    one_pos (by intro; norm_num)).2.1
  norm_num [shares]

example : log (economy.utility (fun _ => 1 / 4)) = 0 := by
  have norm : log economy.A = log (Fintype.card Unit) - economy.aggregateOffset := by
    norm_num [Economy.aggregateOffset, economy, log_div]
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  have out := (Economy.influenceWeightedOutput equilibrium (by intro; norm_num)
    one_pos (by intro; norm_num)).2.2.2.2.2.2 norm
  simpa using out.2.1

example : Economics.Consumer.expenditure economy.utility {b | ∀ i, 0 ≤ b i} (fun _ => 4) 1 = 1 := by
  rw [← (economy.unitExpenditureIndex_spec (p := fun _ => 4) (by intro; norm_num)).2.1]
  norm_num [Economy.unitExpenditureIndex, MathlibExt.Economics.Producer.cobbDouglasCost, economy]

end DomainsTest.Economics.InputOutput.InfluenceWeightedOutput
