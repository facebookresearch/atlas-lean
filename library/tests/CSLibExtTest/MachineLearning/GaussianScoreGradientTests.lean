/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GaussianScoreGradient
public import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-!
# Tests for the Gaussian score gradient

The action has the law `N(0, 1)` and the noise of the reward is an independent fair sign, `1`
or `-1` with probability `1/2`, on the product space `ℝ × Bool`. The reward has the value `0`, the
slope `1` and the curvature `-1` at `0`, and the exploration variance is `1`.

* The estimate is unbiased, with mean `1`, for every baseline.
* Its variance is `9/2` with the best baseline `-3/2`, and `11/2` with the mean reward `-1/2` as
  baseline.
* The bound `2 + √6` on the variance with the best baseline holds and is not attained at the
  exploration variance `1`.

Every hypothesis is proved.
-/

@[expose] public section

namespace Cslib.MachineLearning.GaussianScoreGradientTests

open MeasureTheory ProbabilityTheory Real Cslib.MachineLearning.GaussianScoreGradient
open scoped NNReal

-- The fair sign on `Bool`.
private noncomputable def fair : Measure Bool := uniformOn Set.univ

-- The action and the sign, independent.
private noncomputable def P : Measure (ℝ × Bool) := (gaussianReal 0 1).prod fair

private instance : IsProbabilityMeasure fair := by
  unfold fair; infer_instance

private instance : IsProbabilityMeasure P := by
  unfold P fair; infer_instance

-- The noise of the reward: `1` or `-1`.
private def sign (b : Bool) : ℝ := if b then 1 else -1

private lemma hasLaw_fst : HasLaw Prod.fst (gaussianReal 0 1) P where
  aemeasurable := measurable_fst.aemeasurable
  map_eq := by
    unfold P
    rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma hasLaw_snd : HasLaw Prod.snd fair P where
  aemeasurable := measurable_snd.aemeasurable
  map_eq := by
    unfold P fair
    rw [Measure.map_snd_prod]
    simp

private lemma indep : IndepFun Prod.fst (fun ω : ℝ × Bool => sign ω.2) P := by
  have h : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_hasLaw_prodMk_prod hasLaw_fst hasLaw_snd]
    exact ⟨measurable_id.aemeasurable, by simp [P]⟩
  exact h.comp measurable_id (measurable_of_countable sign)

-- The integral of a function of the sign.
private lemma integral_sign (f : ℝ → ℝ) :
    ∫ ω, f (sign ω.2) ∂P = (f 1 + f (-1)) / 2 := by
  have h := hasLaw_snd.integral_comp (f := fun b => f (sign b))
    (measurable_of_countable _).aestronglyMeasurable
  simp only [Function.comp_def] at h
  rw [h, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [fair, measureReal_def, uniformOn_univ, Measure.count_singleton, sign]
  norm_num
  ring

private lemma memLp_sign : MemLp (fun ω : ℝ × Bool => sign ω.2) 2 P :=
  MemLp.of_bound (measurable_of_countable sign |>.comp measurable_snd).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by cases ω.2 <;> simp [sign])

private lemma mean_sign : ∫ ω, sign ω.2 ∂P = 0 := by
  simpa using integral_sign (fun x => x)

private lemma sq_sign : ∫ ω, sign ω.2 ^ 2 ∂P = 1 ^ 2 := by
  rw [integral_sign (fun x => x ^ 2)]
  norm_num

/-! ### The theorems on this space -/

-- The estimate is unbiased for every baseline, and its mean is the derivative of the mean reward.
example (b : ℝ) :
    ∫ ω, scoreEstimate 0 1 1 0 1 b ω.1 (sign ω.2) ∂P = 1 ∧
    HasDerivAt (fun m => ∫ x, quadReward 0 1 1 0 x ∂gaussianReal m 1) 1 0 :=
  have h := scoreEstimate_unbiased (f₀ := 0) (g := 1) (k := 1) hasLaw_fst one_ne_zero
    (memLp_sign.integrable one_le_two) mean_sign indep b
  ⟨h.2.1, h.2.2⟩

-- The two baselines.
example :
    Var[fun ω => scoreEstimate 0 1 1 0 1 (bestBaseline 0 1 1) ω.1 (sign ω.2); P] = 9 / 2 ∧
    Var[fun ω => scoreEstimate 0 1 1 0 1 (0 - 1 / 2 * (1 : ℝ≥0)) ω.1 (sign ω.2); P] = 11 / 2 := by
  have h := bestBaseline_spec (f₀ := 0) (g := 1) (k := 1) hasLaw_fst one_ne_zero memLp_sign
    mean_sign sq_sign indep
  have hv := (variance_scoreEstimate (f₀ := 0) (g := 1) (k := 1) hasLaw_fst one_ne_zero memLp_sign
    mean_sign sq_sign indep (bestBaseline 0 1 1)).2
  rw [sub_self] at hv
  have h9 : Var[fun ω => scoreEstimate 0 1 1 0 1 (bestBaseline 0 1 1) ω.1 (sign ω.2); P] =
      9 / 2 := by
    rw [hv]; norm_num
  refine ⟨h9, ?_⟩
  rw [h.2.2, h9]
  norm_num

-- The mean reward is `-1/2`.
example : ∫ ω, (quadReward 0 1 1 0 ω.1 + sign ω.2) ∂P = 0 - 1 / 2 * (1 : ℝ≥0) :=
  (bestBaseline_spec (f₀ := 0) (g := 1) (k := 1) hasLaw_fst one_ne_zero memLp_sign mean_sign
    sq_sign indep).2.1

-- The bound `2 + √6` holds and is not attained at the exploration variance `1`.
example :
    2 * 1 ^ 2 + √6 * |1| * |1| ≤
      Var[fun ω => scoreEstimate 0 1 1 0 1 (bestBaseline 0 1 1) ω.1 (sign ω.2); P] ∧
    Var[fun ω => scoreEstimate 0 1 1 0 1 (bestBaseline 0 1 1) ω.1 (sign ω.2); P] ≠
      2 * 1 ^ 2 + √6 * |1| * |1| := by
  have h := best_exploration_noise (f₀ := 0) (g := 1) (k := 1) hasLaw_fst one_ne_zero memLp_sign
    mean_sign sq_sign indep
  refine ⟨h.1, fun he => ?_⟩
  have := (h.2 one_ne_zero).1 he
  have h23 : √(2 / 3 : ℝ) < 1 := by
    rw [sqrt_lt' one_pos]; norm_num
  have e : ((1 : ℝ≥0) : ℝ) = √(2 / 3) := by
    rw [this, abs_one, mul_one, div_one]
  rw [← e] at h23
  simp at h23

end Cslib.MachineLearning.GaussianScoreGradientTests
