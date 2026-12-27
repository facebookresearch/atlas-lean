/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OneFlipLeastFavorablePriors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory

example :
    let q : unitInterval := ⟨1/4, by constructor <;> norm_num⟩
    let t : unitInterval := ⟨3/4, by constructor <;> norm_num⟩
    let w : unitInterval := ⟨2/3, by constructor <;> norm_num⟩
    let f : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
    let μ := bernoulliMeasure q (1 : unitInterval) w
    let ν := bernoulliMeasure q t f
    let R := fun (π : Measure unitInterval) (a b : ℝ) =>
      ∫ p, ((1 - (p : ℝ)) * (a - p) ^ 2 + (p : ℝ) * (b - p) ^ 2) ∂π
    let B := fun π => sInf (Set.range fun z : ℝ × ℝ => R π z.1 z.2)
    B μ = 1/16 ∧ R μ 0 1 = 1/8 ∧
      (∫ p : unitInterval, (p : ℝ) ∂ν) = 1/2 ∧ B ν < 1/16 ∧ R ν (3/8) (5/8) = 3/64 := by
  intro q t w f μ ν R B
  have hμ := InformationTheory.one_flip_least_favorable_priors.2.2.1 μ
    (by dsimp only [μ]; infer_instance)
  have hν := InformationTheory.one_flip_least_favorable_priors.2.2.1 ν
    (by dsimp only [ν]; infer_instance)
  have mμ : (∫ p : unitInterval, (p : ℝ) ∂μ) = 1/2 := by
    norm_num [μ, q, w, integral_bernoulliMeasure, smul_eq_mul]
  have sμ : (∫ p : unitInterval, (p : ℝ) ^ 2 ∂μ) = 3/8 := by
    norm_num [μ, q, w, integral_bernoulliMeasure, smul_eq_mul]
  have mν : (∫ p : unitInterval, (p : ℝ) ∂ν) = 1/2 := by
    norm_num [ν, q, t, f, integral_bernoulliMeasure, smul_eq_mul]
  have sν : (∫ p : unitInterval, (p : ℝ) ^ 2 ∂ν) = 5/16 := by
    norm_num [ν, q, t, f, integral_bernoulliMeasure, smul_eq_mul]
  have eqμ : B μ = 1/16 := hμ.2.1.mpr ⟨mμ, sμ⟩
  have ltν : B ν < 1/16 := by
    apply lt_of_le_of_ne hν.1
    intro he
    have hh := (hν.2.1.mp he).2
    linarith only [sν, hh]
  refine ⟨eqμ, ?_, mν, ltν, ?_⟩
  · calc
      _ = 1/16 + (((0 : ℝ) - 1/4) ^ 2 + (1 - 3/4) ^ 2) / 2 := hμ.2.2 eqμ 0 1
      _ = _ := by norm_num
  · norm_num [R, ν, q, t, f, integral_bernoulliMeasure, smul_eq_mul]
