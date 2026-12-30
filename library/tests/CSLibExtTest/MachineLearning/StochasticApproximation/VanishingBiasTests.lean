/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.StochasticApproximation.VanishingBias
import Mathlib.Tactic

/-!
# Tests for stochastic approximation with a vanishing bias and for SARSA

* Without bias, the first theorem is the convergence of bounded contracting iterations.
* One SARSA update from `Q₀ = 0` with reward `1`, `γ = 1/2` and step `1/2` gives `1/2`.
* Greedy policies (the Q-learning case of the policies) and `ε`-greedy policies with `ε_t → 0`
  satisfy the condition on the non-greedy probabilities.
-/

open MeasureTheory Filter Topology Finset
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.VanishingBias
open Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExtTest.MachineLearning.StochasticApproximation.VanishingBias

variable {Ω ι : Type*}

-- Without bias: bounded iterates of a contracting iteration with centred noise converge.
example {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    [Finite ι] {F : (ι → ℝ) → ι → ℝ} {α w : ι → ℕ → Ω → ℝ} {x : ℕ → Ω → ι → ℝ}
    {v xstar : ι → ℝ} {β A B C : ℝ}
    (hx : ∀ t ω i, x (t + 1) ω i = x t ω i + α i t ω * (F (x t ω) i - x t ω i + w i t ω))
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hv : ∀ i, 0 < v i) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    (hbdd : ∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) :=
  ae_tendsto_of_contraction_of_tendsto_bias (b := fun _ _ _ => 0)
    (fun t ω i => by rw [hx]; ring) hx0 hw_meas (fun _ _ => stronglyMeasurable_const)
    hα_adapted hF_meas hw hα01 hα_div hα_sq (ae_of_all _ fun _ _ => tendsto_const_nhds) hv hβ1
    hF hbdd

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] [DecidableEq S] [DecidableEq A]

-- One SARSA update from `0` with reward `1`, `γ = 1/2` and step `1/2` gives `1/2`.
example {M : MDP S A ℝ} {st : ℕ → Ω → S} {at' : ℕ → Ω → A} {sn : ℕ → Ω → S}
    {an : ℕ → Ω → A} {α : ℕ → Ω → ℝ} {Q : ℕ → Ω → S × A → ℝ}
    (hQ : ∀ t ω p, Q (t + 1) ω p = if p = (st t ω, at' t ω) then
      (1 - α t ω) * Q t ω p + α t ω * (M.reward p.1 p.2 + 1 / 2 * Q t ω (sn t ω, an t ω))
      else Q t ω p)
    (hQ0 : ∀ ω, Q 0 ω = 0) (hr : ∀ s a, M.reward s a = 1) (hα : ∀ ω, α 0 ω = 1 / 2) (ω : Ω) :
    Q 1 ω (st 0 ω, at' 0 ω) = 1 / 2 := by
  rw [hQ]
  simp only [↓reduceIte, hQ0, hr, hα, Pi.zero_apply]
  norm_num

-- Greedy policies, as in Q-learning, satisfy the condition on the non-greedy probabilities.
example {Q : ℕ → S × A → ℝ} {π : ℕ → S → A → ℝ}
    (hgreedy : ∀ t y c, Q t (y, c) < qMax (Q t) y → π t y c = 0) (y : S) :
    Tendsto (fun t => ∑ c ∈ univ.filter (fun c => Q t (y, c) < qMax (Q t) y), π t y c)
      atTop (𝓝 0) := by
  have h : ∀ t, ∑ c ∈ univ.filter (fun c => Q t (y, c) < qMax (Q t) y), π t y c = 0 :=
    fun t => sum_eq_zero fun c hc => hgreedy t y c (mem_filter.1 hc).2
  simp only [h]
  exact tendsto_const_nhds

-- `ε`-greedy policies with `ε_t → 0` satisfy the condition on the non-greedy probabilities.
example {Q : ℕ → S × A → ℝ} {ε : ℕ → ℝ} {g : ℕ → S → A}
    (hg : ∀ t y, Q t (y, g t y) = qMax (Q t) y) (hε : ∀ t, 0 ≤ ε t)
    (hε0 : Tendsto ε atTop (𝓝 0)) (y : S) :
    Tendsto (fun t => ∑ c ∈ univ.filter (fun c => Q t (y, c) < qMax (Q t) y),
      ((1 - ε t) * (if c = g t y then 1 else 0) + ε t / Fintype.card A)) atTop (𝓝 0) := by
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine squeeze_zero (fun t => sum_nonneg fun c hc => ?_) (fun t => ?_) hε0
  · have hc' : c ≠ g t y := fun h => by
      have := (mem_filter.1 hc).2
      rw [h, hg] at this
      exact lt_irrefl _ this
    simp only [hc', ite_false, mul_zero, zero_add]
    exact div_nonneg (hε t) hcard.le
  · have e : ∀ c ∈ univ.filter (fun c => Q t (y, c) < qMax (Q t) y),
        (1 - ε t) * (if c = g t y then 1 else 0) + ε t / Fintype.card A =
          ε t / Fintype.card A := fun c hc => by
      have hc' : c ≠ g t y := fun h => by
        have := (mem_filter.1 hc).2
        rw [h, hg] at this
        exact lt_irrefl _ this
      simp [hc']
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
    calc ((univ.filter fun c => Q t (y, c) < qMax (Q t) y).card : ℝ) * (ε t / Fintype.card A)
        ≤ (Fintype.card A : ℝ) * (ε t / Fintype.card A) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hε t) hcard.le)
          exact_mod_cast card_le_univ _
      _ = ε t := by field_simp

end CSLibExtTest.MachineLearning.StochasticApproximation.VanishingBias
