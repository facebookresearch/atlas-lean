/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.HedgeStochasticRegime
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Tests for Hedge with decreasing rates in the stochastic regime

* Two experts with the constant losses $0$ and $1$: the first round costs $1/2$, and the regret
  against the first expert after $T$ rounds lies between $0$ and $\sqrt{T \log 2}$.
* Two experts whose losses are drawn independently in each round, $(0, 1)$ or $(1/2, 1/2)$ with
  probability $1/2$ each: the mean losses are $1/4$ and $3/4$, the gap is $\Delta = 1/2$, every
  hypothesis of the stochastic bound holds, and the expected regret is at most
  $12 \log 2 + 162$ for every horizon.
-/

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.HedgeStochasticRegime

namespace CSLibExtTest.MachineLearning.HedgeStochasticRegime

/-- The constant losses `0` and `1`. -/
noncomputable def constLoss : ℕ → Fin 2 → ℝ := fun _ => ![0, 1]

/-- The constant losses lie in `[0, 1]`. -/
theorem constLoss_mem (t : ℕ) (i : Fin 2) : 0 ≤ constLoss t i ∧ constLoss t i ≤ 1 := by
  fin_cases i <;> norm_num [constLoss]

/-- **Constant losses, first round.** The weights start uniform, so the first round costs
$1/2$ more than the expert with loss $0$. -/
theorem constLoss_first_round :
    ∑ i, weight constLoss 0 i * constLoss 0 i - constLoss 0 0 = 1 / 2 := by
  simp [weight, cumLoss, constLoss, Fin.sum_univ_two]

/-- **Constant losses, all rounds.** Against the expert with loss $0$, the regret after $T$ rounds
lies between $0$ and $\sqrt{T \log 2}$. -/
theorem constLoss_regret (T : ℕ) :
    0 ≤ ∑ t ∈ range T, (∑ i, weight constLoss t i * constLoss t i - constLoss t 0) ∧
      ∑ t ∈ range T, (∑ i, weight constLoss t i * constLoss t i - constLoss t 0) ≤
        √(T * Real.log 2) := by
  refine ⟨sum_nonneg fun t _ => ?_,
    by exact_mod_cast (hedge_regret_le_sqrt constLoss constLoss_mem T 0)⟩
  have hw : 0 ≤ weight constLoss t 1 :=
    div_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)
  simp [Fin.sum_univ_two, constLoss]
  exact hw

/-- The uniform law on `Bool`. -/
noncomputable abbrev coin : Measure Bool :=
  (PMF.ofFintype (fun _ => 2⁻¹) (by
    rw [Fintype.sum_bool]
    exact ENNReal.inv_two_add_inv_two)).toMeasure

/-- The losses of a round: `(0, 1)` on heads and `(1/2, 1/2)` on tails. -/
noncomputable def coinLoss (b : Bool) : Fin 2 → ℝ := if b then ![0, 1] else ![1 / 2, 1 / 2]

/-- The losses of all rounds, read off a sequence of coin tosses. -/
noncomputable def tossLoss (t : ℕ) (ω : ℕ → Bool) : Fin 2 → ℝ := coinLoss (ω t)

-- Under the product of uniform laws, `∫ f (ω t) = (f true + f false) / 2`.
private lemma integral_toss (f : Bool → ℝ) (t : ℕ) :
    ∫ ω, f (ω t) ∂(Measure.infinitePi fun _ : ℕ => coin) = (f true + f false) / 2 := by
  have h := Measure.infinitePi_map_eval (fun _ : ℕ => coin) t
  calc ∫ ω, f (ω t) ∂(Measure.infinitePi fun _ : ℕ => coin)
      = ∫ b, f b ∂((Measure.infinitePi fun _ : ℕ => coin).map (Function.eval t)) :=
        (integral_map (measurable_pi_apply t).aemeasurable
          (measurable_of_countable f).aestronglyMeasurable).symm
    _ = ∫ b, f b ∂coin := by rw [h]
    _ = (f true + f false) / 2 := by
        rw [PMF.integral_eq_sum]
        simp [PMF.ofFintype_apply]
        ring

/-- **A gap of $1/2$.** In each round, independently, the losses of the two experts are $(0, 1)$
or $(1/2, 1/2)$ with probability $1/2$ each. Every hypothesis of the stochastic bound holds, with
the gap $1/2$ between the mean losses $3/4$ and $1/4$, and the expected regret of Hedge with the
rates $2 \sqrt{\log 2 / t}$ against the first expert is at most $12 \log 2 + 162$ for every
horizon $T$. -/
theorem half_gap (T : ℕ) :
    (Measure.infinitePi fun _ : ℕ => coin)[fun ω => ∑ t ∈ range T,
      (∑ i, weight (fun u => tossLoss u ω) t i * tossLoss t ω i - tossLoss t ω 0)] ≤
        12 * Real.log 2 + 162 := by
  have hmeas : ∀ t, Measurable (tossLoss t) := fun t =>
    (measurable_of_countable coinLoss).comp (measurable_pi_apply t)
  have hind : iIndepFun tossLoss (Measure.infinitePi fun _ : ℕ => coin) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => coinLoss)
      fun _ => measurable_of_countable coinLoss
  have hℓ : ∀ t ω i, 0 ≤ tossLoss t ω i ∧ tossLoss t ω i ≤ 1 := by
    intro t ω i
    simp only [tossLoss, coinLoss]
    split_ifs <;> fin_cases i <;> norm_num
  have hmean : ∀ t i, (Measure.infinitePi fun _ : ℕ => coin)[fun ω => tossLoss t ω i] =
      (coinLoss true i + coinLoss false i) / 2 := fun t i =>
    integral_toss (fun b => coinLoss b i) t
  have hg : ∀ t i, (Measure.infinitePi fun _ : ℕ => coin)[fun ω => tossLoss t ω i] -
      (Measure.infinitePi fun _ : ℕ => coin)[fun ω => tossLoss t ω 0] = ![0, 1 / 2] i := by
    intro t i
    rw [hmean, hmean]
    fin_cases i <;> norm_num [coinLoss]
  have h := hedge_stochastic_regret hmeas hind hℓ hg (Δ := 1 / 2) (by norm_num)
    (fun i hi => by fin_cases i <;> simp_all) T
  calc _ ≤ (6 * Real.log (2 : ℕ) + 81) / (1 / 2) := h
    _ = 12 * Real.log 2 + 162 := by push_cast; ring

end CSLibExtTest.MachineLearning.HedgeStochasticRegime
