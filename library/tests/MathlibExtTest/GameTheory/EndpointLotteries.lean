/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EndpointLotteries
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic

/-! # A diffuse minimizer and a separately affine game with unequal optimal parameters -/

open Set MeasureTheory ProbabilityTheory
open scoped unitInterval
open MathlibExt.GameTheory.EndpointLotteries MathlibExt.GameTheory.CompactMixedMinimax

namespace MathlibExtTest.EndpointLotteries

-- Length measure is optimal for the column player, but not for the row player.
example : let U := (volume : Measure I).toProbabilityMeasure
    (∀ μ, expectedGain distanceGain μ U ≤ 1 / 2) ∧
      ¬ (∀ ν, 1 / 2 ≤ expectedGain distanceGain U ν) := by
  intro U
  constructor
  · apply (distance_column_optimal_iff U).2
    change ∫ y : I, (y : ℝ) = 1/2
    have sym := unitInterval.measurePreserving_symm.integral_comp
      unitInterval.symmMeasurableEquiv.measurableEmbedding (fun y : I => (y : ℝ))
    change (∫ y : I, 1 - (y : ℝ)) = ∫ y : I, (y : ℝ) at sym
    have int : Integrable (fun y : I => (y : ℝ)) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_sub (integrable_const _) int] at sym
    simp only [integral_const, probReal_univ, one_smul] at sym
    linarith
  · intro h
    have eq := (distance_row_optimal_iff U).1 h
    have atOne := congrArg (fun m : Measure I => m.real ({1} : Set I)) eq
    change (volume : Measure I).real {1} = (bernoulliMeasure _ _ _).real {1} at atOne
    rw [bernoulliMeasure_real_apply _ (measurableSet_singleton _)] at atOne
    norm_num [measureReal_def] at atOne

private def gain (x y : ℝ) := 3*x*y - x - 2*y

-- The row puts 2/3 on one while the column chooses 1/3. Reversing the roles or silently
-- imposing joint convexity would miss this separately affine saddle.
example : let p : I := ⟨2/3, by constructor <;> norm_num⟩
    let y : I := ⟨1/3, by constructor <;> norm_num⟩
    ∀ μ ν : ProbabilityMeasure I,
      (∫ x : I, gain x y ∂(μ : Measure I)) ≤ -(2/3) ∧
      -(2/3) ≤ ∫ x : I, ∫ z : I, gain x z ∂(ν : Measure I) ∂(bernoulliMeasure 1 0 p) := by
  intro p₀ y₀
  have cvx y : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x => gain x y) := by
    refine ⟨convex_Icc .., ?_⟩
    intro a _ b _ r s _ _ hrs
    simp only [gain, smul_eq_mul]; apply le_of_eq; linear_combination 2*y*hrs
  have cvy x : ConvexOn ℝ (Icc (0 : ℝ) 1) (gain x) := by
    refine ⟨convex_Icc .., ?_⟩
    intro a _ b _ r s _ _ hrs
    simp only [gain, smul_eq_mul]; apply le_of_eq; linear_combination x*hrs
  have hc : Continuous (Function.uncurry gain) := by
    change Continuous (fun z : ℝ × ℝ => 3*z.1*z.2 - z.1 - 2*z.2); fun_prop
  obtain ⟨p, y, h⟩ := exists_endpoint_pure_saddle gain hc.continuousOn
    (fun y _ => cvx y) (fun x _ => cvy x)
  let pure (t : I) := (Measure.dirac t).toProbabilityMeasure
  let mix (a b : ℝ) := a * gain 1 b + (1-a) * gain 0 b
  have bounds (x z : I) : gain x y ≤ mix p y ∧ mix p y ≤ mix p z := by
    have v := h (pure x) (pure z)
    change (∫ w : I, gain w y ∂Measure.dirac x) ≤ _ ∧ _ ≤ ∫ w : I,
      ∫ u : I, gain w u ∂Measure.dirac z ∂(bernoulliMeasure 1 0 p) at v
    simpa only [integral_dirac, integral_bernoulliMeasure, smul_eq_mul, Set.Icc.coe_zero,
      Set.Icc.coe_one, mix] using v
  have lo := (bounds 0 y₀).1
  have hi := (bounds 1 y₀).1
  have top := (bounds 0 y₀).2
  change mix p y ≤ mix p (1/3) at top
  have value : mix p y = -(2/3) := by
    dsimp [mix, gain] at lo hi top ⊢
    norm_num only [Set.Icc.coe_zero, Set.Icc.coe_one] at lo hi
    nlinarith
  have py : y = y₀ := by
    apply Subtype.ext; change (y : ℝ) = 1/3
    rw [value] at lo hi; dsimp [gain] at lo hi; norm_num at lo hi; linarith
  have pz := (bounds 0 0).2
  have po := (bounds 0 1).2
  rw [value] at pz po
  have pp : p = p₀ := by
    apply Subtype.ext; change (p : ℝ) = 2/3
    dsimp [mix, gain] at pz po; norm_num at pz po; linarith
  subst p; subst y
  intro μ ν
  have res := h μ ν
  have mid : (∫ x : I, gain x y₀ ∂(bernoulliMeasure (1 : I) 0 p₀)) = -(2/3) := by
    rw [integral_bernoulliMeasure]; exact value
  rwa [mid] at res

end MathlibExtTest.EndpointLotteries
