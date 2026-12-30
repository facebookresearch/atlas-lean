/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.GroupNormalizationBias
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic

/-!
# Tests for the normalization biases of GRPO

* A constant reward has advantage `0`, so the population GRPO direction is `0`.
* The two-point logistic family on `Bool`, with probabilities `σ(θ)` and `1 - σ(θ)` for `θ ∈ ℝ`,
  and the reward `1` on `true`: for `ε = 1` the population GRPO direction is the gradient of
  `arcsin ((2σ(θ) - 1) / √5)`.
* With every length `1` and baseline `0`, the length-normalized direction is the gradient of the
  expected reward.
* Length normalization with the lengths `0` (for `false`) and `2` (for `true`) and the baseline
  `2/5`: at `θ = 0` the direction is `3/40`, from the theorem and from the definition directly,
  not the gradient `1/4` of the expected reward.
* Two prompts with weights `1/2`, rewards of variances `σ(1 - σ)` and `0`, and `ε = 1`: the
  averaged direction is the gradient of the weighted sum of the two arcsines.
* At `θ = 0` with `ε = -1/4` the normalizer is `0`, and both sides of the closed form are `0`;
  with `ε = -1/8` the hypothesis `p(1 - p) + ε > 0` still holds and the arcsine form applies.
-/

open Cslib.MachineLearning Cslib.MachineLearning.GroupNormalizationBias Real
open scoped Gradient

namespace CSLibExtTest.MachineLearning.VerifiableRewards.GroupNormalizationBias

-- A constant reward has advantage `0`, so the population GRPO direction is `0`.
example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : E → X → PMF Y) (c ε : ℝ)
    (x : X) (θ : E) :
    stdNormalizedDirection p (fun _ _ => c) ε x θ = 0 := by
  simp [stdNormalizedDirection, GroupRelativeAdvantage.populationAdvantage,
    MeasureTheory.integral_const]

private noncomputable def bern (θ : ℝ) (_ : Unit) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then sigmoid θ else 1 - sigmoid θ)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add (sigmoid_nonneg θ) (by linarith [sigmoid_lt_one θ])]
    simp)

private theorem bern_toReal (θ : ℝ) (u : Unit) (b : Bool) :
    (bern θ u b).toReal = if b then sigmoid θ else 1 - sigmoid θ := by
  rw [bern, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact sigmoid_nonneg θ
  · linarith [sigmoid_lt_one θ]

private theorem bern_pos (θ : ℝ) (u : Unit) (b : Bool) : 0 < bern θ u b := by
  rw [bern, PMF.ofFintype_apply, ENNReal.ofReal_pos]
  split_ifs
  · exact sigmoid_pos θ
  · linarith [sigmoid_lt_one θ]

private theorem bern_differentiableAt (θ : ℝ) (u : Unit) (b : Bool) :
    DifferentiableAt ℝ (fun θ' => (bern θ' u b).toReal) θ := by
  simp_rw [bern_toReal]
  cases b
  · exact (differentiableAt_const 1).sub (hasDerivAt_sigmoid θ).differentiableAt
  · exact (hasDerivAt_sigmoid θ).differentiableAt

private def win (_ : Unit) (b : Bool) : ℝ := if b then 1 else 0

-- For `ε = 1` the population GRPO direction of the logistic family is the gradient of
-- `arcsin ((2σ(θ) - 1) / √5)`.
example (θ : ℝ) :
    stdNormalizedDirection bern win 1 () θ =
      ∇ (fun θ' => arcsin ((2 * sigmoid θ' - 1) / √5)) θ := by
  have h := stdNormalizedDirection_eq_gradient_arcsin bern win 1 () (θ := θ)
    (fun b => by cases b <;> simp [win]) (bern_pos θ ()) (bern_differentiableAt θ ())
  have hJ : ∀ θ', ∑ b, (bern θ' () b).toReal * win () b = sigmoid θ' := fun θ' => by
    simp [bern_toReal, win]
  obtain ⟨⟨h0, h1⟩, -, -, h3⟩ := h
  have hV : 0 < (∑ b, (bern θ () b).toReal * win () b) *
      (1 - ∑ b, (bern θ () b).toReal * win () b) + 1 := by nlinarith
  rw [h3 hV]
  congr 1
  funext θ'
  rw [hJ θ']
  norm_num

-- With every length `1` and baseline `0`, the length-normalized direction is the gradient of
-- the expected reward.
example {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype Y] (p : E → X → PMF Y) (r : X → Y → ℝ) (x : X) {θ : E} (hpos : ∀ y, 0 < p θ x y)
    (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' x y).toReal) θ) :
    ∑ y, ((p θ x y).toReal * ((r x y - 0) / ((fun _ => 1) y : ℕ))) •
        ∇ (fun θ' => Real.log (p θ' x y).toReal) θ =
      ∇ (fun θ' => ∑ y, (p θ' x y).toReal * r x y) θ := by
  rw [lengthNormalized_eq_gradient p r (fun _ => 1) 0 x hpos hdiff]
  simp

-- The reward `1` on `true` is binary.
private theorem win_binary (b : Bool) : win () b = 0 ∨ win () b = 1 := by
  cases b <;> simp [win]

private theorem sum_bern_win (θ : ℝ) : ∑ b, (bern θ () b).toReal * win () b = sigmoid θ := by
  simp [bern_toReal, win]

/-! ### Length normalization with unequal lengths, a zero length and a baseline -/

-- Lengths `0` for `false` and `2` for `true`.
private def lenB (b : Bool) : ℕ := if b then 2 else 0

-- With the baseline `2/5`, at `θ = 0`: the objective is `σ(θ)/2 - (2/5) σ(θ)/2 = (3/10) σ(θ)`,
-- whose derivative at `0` is `(3/10) · 1/4 = 3/40`, not the `1/4` of the expected reward.
example :
    ∑ b, ((bern 0 () b).toReal * ((win () b - 2 / 5) / lenB b)) •
        ∇ (fun θ' => Real.log (bern θ' () b).toReal) 0 = 3 / 40 := by
  rw [lengthNormalized_eq_gradient bern win lenB (2 / 5) () (bern_pos 0 ())
    (bern_differentiableAt 0 ())]
  have hf : (fun θ' => ∑ b, (bern θ' () b).toReal * (win () b / lenB b) -
      2 / 5 * ∑ b, (bern θ' () b).toReal / lenB b) = fun θ' => 3 / 10 * sigmoid θ' := by
    funext θ'
    simp [bern_toReal, win, lenB]
    ring
  rw [hf, ((hasDerivAt_sigmoid 0).const_mul (3 / 10 : ℝ)).hasGradientAt'.gradient, sigmoid_zero]
  norm_num

-- The same value from the definition: the response of length `0` contributes `0`, and the other
-- contributes `σ(0) · (1 - 2/5)/2 · (log σ)'(0) = 1/2 · 3/10 · 1/2`.
example :
    ∑ b, ((bern 0 () b).toReal * ((win () b - 2 / 5) / lenB b)) •
        ∇ (fun θ' => Real.log (bern θ' () b).toReal) 0 = 3 / 40 := by
  have hlog : ∇ (fun θ' => Real.log (sigmoid θ')) 0 = 1 / 2 := by
    rw [((hasDerivAt_sigmoid 0).log (sigmoid_pos 0).ne').hasGradientAt'.gradient, sigmoid_zero]
    norm_num
  simp [bern_toReal, win, lenB, hlog, sigmoid_zero]
  norm_num

/-! ### Two prompts -/

-- The prompt `true` has the reward `1` on `true`; the prompt `false` has the reward `0`.
private def win2 (x b : Bool) : ℝ := if x && b then 1 else 0

private noncomputable def bern2 (θ : ℝ) (_ : Bool) : PMF Bool := bern θ ()

-- With weights `1/2` and `ε = 1`, the averaged direction is the gradient of
-- `(1/2) arcsin ((2σ(θ) - 1)/√5) + (1/2) arcsin (-1/√5)`.
example (θ : ℝ) :
    ∑ x, (bern 0 () x).toReal • stdNormalizedDirection bern2 win2 1 x θ =
      ∇ (fun θ' => 1 / 2 * arcsin ((2 * sigmoid θ' - 1) / √5) + 1 / 2 * arcsin (-1 / √5)) θ := by
  have hr : ∀ x b, win2 x b = 0 ∨ win2 x b = 1 := fun x b => by
    cases x <;> cases b <;> simp [win2]
  have hV : ∀ x, 0 < (∑ b, (bern2 θ x b).toReal * win2 x b) *
      (1 - ∑ b, (bern2 θ x b).toReal * win2 x b) + 1 := fun x => by
    obtain ⟨⟨h0, h1⟩, -⟩ := variance_toMeasure_of_binary (bern2 θ x) (win2 x) (hr x)
    nlinarith
  rw [sum_stdNormalizedDirection_eq_gradient_arcsin (bern 0 ()) bern2 win2 1 hr
    (fun _ => bern_pos θ ()) (fun _ => bern_differentiableAt θ ()) hV]
  congr 1
  funext θ'
  simp [bern2, bern_toReal, win2, sigmoid_zero]
  norm_num

/-! ### The closed form at a zero normalizer and at a negative `ε` -/

-- At `θ = 0`, `p = σ(0) = 1/2`; with `ε = -1/4` the normalizer `√(p(1 - p) + ε)` is `0`, and both
-- sides of the closed form are `0`, although the reward gradient `σ'(0) = 1/4` is not.
example :
    stdNormalizedDirection bern win (-1 / 4) () 0 = 0 ∧
      (√((∑ b, (bern 0 () b).toReal * win () b) * (1 - ∑ b, (bern 0 () b).toReal * win () b) +
        -1 / 4))⁻¹ • ∇ (fun θ' => ∑ b, (bern θ' () b).toReal * win () b) 0 = 0 := by
  obtain ⟨-, -, h2, -⟩ := stdNormalizedDirection_eq_gradient_arcsin bern win (-1 / 4) () (θ := 0)
    win_binary (bern_pos 0 ()) (bern_differentiableAt 0 ())
  have hrhs : (√((∑ b, (bern 0 () b).toReal * win () b) *
      (1 - ∑ b, (bern 0 () b).toReal * win () b) + -1 / 4))⁻¹ •
        ∇ (fun θ' => ∑ b, (bern θ' () b).toReal * win () b) 0 = 0 := by
    rw [sum_bern_win, sigmoid_zero]
    norm_num
  exact ⟨h2.trans hrhs, hrhs⟩

-- With `ε = -1/8 < 0` at `θ = 0`, `p(1 - p) + ε = 1/8 > 0`, so the arcsine form applies, with
-- `√(1 + 4ε) = √(1/2)`.
example :
    stdNormalizedDirection bern win (-1 / 8) () 0 =
      ∇ (fun θ' => arcsin ((2 * sigmoid θ' - 1) / √(1 / 2))) 0 := by
  obtain ⟨-, -, -, h3⟩ := stdNormalizedDirection_eq_gradient_arcsin bern win (-1 / 8) () (θ := 0)
    win_binary (bern_pos 0 ()) (bern_differentiableAt 0 ())
  rw [h3 (by rw [sum_bern_win, sigmoid_zero]; norm_num)]
  congr 1
  funext θ'
  rw [sum_bern_win]
  norm_num

end CSLibExtTest.MachineLearning.VerifiableRewards.GroupNormalizationBias
