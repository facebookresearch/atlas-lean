/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.QuasispeciesExcursion
import Mathlib.Tactic.NormNum

open MeasureTheory WantedExt.Biology.QuasispeciesExcursionWanted
open scoped BigOperators

noncomputable section

local instance : MeasurableSpace Bool := ⊤
local instance : DiscreteMeasurableSpace Bool := ⟨fun _ => trivial⟩

private def fitness (b : Bool) : ℝ := if b then 2 else 1
private def mutation : Matrix Bool Bool ℝ := fun _ _ => 1 / 2
private def uniform : Bool → ℝ := fun _ => 1 / 2

private lemma uniform_stationary : IsQuasispeciesStationary Bool fitness mutation uniform := by
  refine ⟨fun _ => by norm_num [uniform], ?_, fun b => ?_⟩
  · norm_num [Fintype.sum_bool, uniform]
  · norm_num [Fintype.sum_bool, fitness, mutation, uniform]

example {Ω : Type*} [MeasurableSpace Ω] (S : ℕ → Ω → Bool) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hS : IsChainWithTransition Bool mutation Ω S μ false) :
    (∃! x, IsQuasispeciesStationary Bool fitness mutation x) ∧
      (∫ ω, excursionDenominator Bool fitness Ω S false (3 / 2) ω ∂μ) = 2 ∧
      ∀ b, (∫ ω, excursionNumerator Bool fitness Ω S false b (3 / 2) ω ∂μ) = 1 := by
  have hf (b : Bool) : 0 < fitness b := by cases b <;> norm_num [fitness]
  have hM (b c : Bool) : 0 < mutation b c := by norm_num [mutation]
  have hrow (b : Bool) : ∑ c, mutation b c = 1 := by norm_num [Fintype.sum_bool, mutation]
  obtain ⟨huniq, hformula⟩ :=
    quasispecies_excursion Bool fitness mutation hf hM hrow Ω S μ false hS
  have hmean : meanFitness Bool fitness uniform = 3 / 2 := by
    norm_num [meanFitness, Fintype.sum_bool, fitness, uniform]
  obtain ⟨hu, hw⟩ := hformula uniform uniform_stationary
  rw [hmean] at hu hw
  have hd : (∫ ω, excursionDenominator Bool fitness Ω S false (3 / 2) ω ∂μ) = 2 := by
    change 1 / 2 = 1 / _ at hw
    exact (inv_injective (by simpa only [one_div] using hw)).symm
  refine ⟨huniq, hd, fun b => ?_⟩
  have hb := hu b
  rw [hd] at hb
  change 1 / 2 = _ / 2 at hb
  exact ((div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).1 hb).symm
