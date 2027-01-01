/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SGDAlmostSureStability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.NormNum

/-!
# Tests for almost-sure and mean-square stability of stochastic gradient descent

The curvatures are $h_t = 9$ or $1$ according to independent fair coins: the probability space is
the product of countably many fair coins, and the runs $x_{t+1} = (1 - \eta h_t) x_t$ from $x_0 = 1$
are defined by recursion.

* With the step $19/20$, the mean square is $\mathbb{E}[x_t^2] = (11401/400)^t$, and almost every
  run tends to $0$.
* With the step $1/2$, almost every run tends to infinity in absolute value.
* The step $19/20$ lies in the set of almost-sure convergence and not in the set of mean-square
  convergence; the step $1/2$ lies in neither.

Every hypothesis of the theorems is proved for these runs.
-/

namespace Cslib.MachineLearning.SGDAlmostSureStability

open MeasureTheory ProbabilityTheory Filter Topology Real

-- The two weights `1/2` of a fair coin sum to `1`.
private lemma sum_half : ∑ _b : Bool, (1 / 2 : ENNReal) = 1 := by
  rw [Fintype.sum_bool, ENNReal.add_halves]

-- A fair coin.
private noncomputable abbrev coin : Measure Bool :=
  (PMF.ofFintype (fun _ => 1 / 2) sum_half).toMeasure

-- Independent fair coins.
private noncomputable abbrev coins : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin

-- The curvature `9` or `1` given by a coin.
private def curv (b : Bool) : ℝ := if b then 9 else 1

-- The curvatures of the steps.
private def hs (t : ℕ) (ω : ℕ → Bool) : ℝ := curv (ω t)

private lemma hs_meas (t : ℕ) : Measurable (hs t) :=
  (measurable_of_finite curv).comp (measurable_pi_apply t)

private lemma hs_indep : iIndepFun hs coins :=
  iIndepFun_infinitePi (X := fun _ => curv) fun _ => measurable_of_finite _

private lemma hs_map (t : ℕ) : coins.map (hs t) = coin.map curv := by
  rw [show hs t = curv ∘ fun ω : ℕ → Bool => ω t from rfl,
    ← Measure.map_map (g := curv) (f := fun ω : ℕ → Bool => ω t) (measurable_of_finite _)
      (measurable_pi_apply t), Measure.infinitePi_map_eval]

private lemma hs_ident (t : ℕ) : IdentDistrib (hs t) (hs 0) coins coins :=
  ⟨(hs_meas t).aemeasurable, (hs_meas 0).aemeasurable, by rw [hs_map, hs_map]⟩

-- Means of functions of the first curvature.
private lemma integral_hs (f : ℝ → ℝ) : ∫ ω, f (hs 0 ω) ∂coins = (f 1 + f 9) / 2 := by
  calc ∫ ω, f (hs 0 ω) ∂coins = ∫ ω, (f ∘ curv) (ω 0) ∂coins := rfl
    _ = ∫ b, (f ∘ curv) b ∂(coins.map fun ω => ω 0) :=
        (integral_map (measurable_pi_apply 0).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable).symm
    _ = ∫ b, (f ∘ curv) b ∂coin := by rw [Measure.infinitePi_map_eval]
    _ = (f 1 + f 9) / 2 := by
        rw [PMF.integral_eq_sum]
        simp only [PMF.ofFintype_apply, Fintype.sum_bool, Function.comp, curv, smul_eq_mul]
        norm_num
        ring

-- The runs from `1` with the step `η`.
private noncomputable def xs (η : ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun ω => (1 - η * hs t ω) * xs η t ω

private lemma integrable_log (η : ℝ) : Integrable (fun ω => log |1 - η * hs 0 ω|) coins := by
  refine Integrable.of_bound (((measurable_of_finite
    (fun b : Bool => log |1 - η * curv b|)).comp (measurable_pi_apply 0)).aestronglyMeasurable)
    (abs (log |1 - η * 1|) + abs (log |1 - η * 9|)) (Eventually.of_forall fun ω => ?_)
  simp only [hs, curv, Real.norm_eq_abs]
  split_ifs
  · have := abs_nonneg (log |1 - η * 1|)
    linarith
  · have := abs_nonneg (log |1 - η * 9|)
    linarith

-- With the step `19/20` the mean square grows like `(11401/400)^t`.
example (t : ℕ) : ∫ ω, xs (19 / 20) t ω ^ 2 ∂coins = (11401 / 400) ^ t := by
  rw [mean_square hs hs_meas hs_indep hs_ident (19 / 20) 1 (xs (19 / 20)) (fun _ => rfl)
    (fun _ _ => rfl) t, integral_hs fun y => (1 - 19 / 20 * y) ^ 2]
  norm_num

-- With the step `19/20` almost every run tends to `0`.
example : ∀ᵐ ω ∂coins, Tendsto (fun t => xs (19 / 20) t ω) atTop (𝓝 0) := by
  have hne : ∀ t ω, 19 / 20 * hs t ω ≠ 1 := by
    intro t ω
    simp only [hs, curv]
    split_ifs <;> norm_num
  have hL : ∫ ω, log |1 - 19 / 20 * hs 0 ω| ∂coins < 0 := by
    rw [integral_hs fun y => log |1 - 19 / 20 * y|]
    have e : log |1 - 19 / 20 * 1| + log |1 - 19 / 20 * 9| = log (151 / 400) := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num [abs_of_pos, abs_of_neg]
    rw [e]
    have := log_neg (by norm_num : (0 : ℝ) < 151 / 400) (by norm_num)
    linarith
  filter_upwards [almost_sure_rate hs hs_indep hs_ident one_ne_zero hne (integrable_log _)
    (xs (19 / 20)) (fun _ => rfl) (fun _ _ => rfl)] with ω hω
  exact hω.2.1 hL

-- With the step `1/2` almost every run tends to infinity.
example : ∀ᵐ ω ∂coins, Tendsto (fun t => |xs (1 / 2) t ω|) atTop atTop := by
  have hne : ∀ t ω, 1 / 2 * hs t ω ≠ 1 := by
    intro t ω
    simp only [hs, curv]
    split_ifs <;> norm_num
  have hL : 0 < ∫ ω, log |1 - 1 / 2 * hs 0 ω| ∂coins := by
    rw [integral_hs fun y => log |1 - 1 / 2 * y|]
    have e : log |1 - 1 / 2 * 1| + log |1 - 1 / 2 * 9| = log (7 / 4) := by
      rw [← log_mul (by norm_num) (by norm_num)]
      norm_num [abs_of_pos, abs_of_neg]
    rw [e]
    have := log_pos (by norm_num : (1 : ℝ) < 7 / 4)
    linarith
  filter_upwards [almost_sure_rate hs hs_indep hs_ident one_ne_zero hne (integrable_log _)
    (xs (1 / 2)) (fun _ => rfl) (fun _ _ => rfl)] with ω hω
  exact hω.2.2 hL

-- The step `19/20` is in the set of almost-sure convergence and not in that of mean-square
-- convergence; the step `1/2` is in neither.
example : ¬ (0 < (19 / 20 : ℝ) ∧ (19 / 20 : ℝ) < 10 / 41) ∧
    (0 < (19 / 20 : ℝ) ∧ (19 / 20 : ℝ) < (5 - √7) / 9 ∨
      (5 + √7) / 9 < (19 / 20 : ℝ) ∧ (19 / 20 : ℝ) < 10 / 9) ∧
    ¬ (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 10 / 41) ∧
    ((5 - √7) / 9 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < (5 + √7) / 9) := by
  have hs : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √7 := Real.sqrt_nonneg 7
  have h1 : √7 < 71 / 20 := by nlinarith
  have h2 : 1 / 2 < √7 := by nlinarith
  refine ⟨by norm_num, Or.inr ⟨by linarith, by norm_num⟩, by norm_num, by constructor <;> linarith⟩

end Cslib.MachineLearning.SGDAlmostSureStability
