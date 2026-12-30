/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.KLRegularizedImprovement
import CSLibExt.Algorithms.Lean.MDP.LocalSurrogate
import MathlibExt.InformationTheory.Pinsker

/-!
# Tests for the gain of a KL-regularized policy improvement step

* `klRow` is the Kullback–Leibler divergence of the laws (`klDiv` of `stdSimplexMeasure`) when
  the first distribution vanishes where the second does.
* One state (a bandit): the occupancy is `1`, and the exact gain is
  `(1 - γ)⁻¹ (β KL(π' ‖ π) + β KL(π ‖ π̂) - β KL(π' ‖ π̂) + ∑ (π' - π)(Q^π - Q̂))`.
* Exact action values: the tilted step `π̂ ∝ π e^{Q^π/β}` never decreases the value.
* An error in the action values: with `β = 1` and `|Q̂ - Q^π| ≤ 1/10`, the tilted step loses at
  most `(1 - γ)⁻¹ / 400`, the bound `ε²/(4β)`, while `2ε = 1/5`.
-/

open Finset MeasureTheory InformationTheory Convexity
open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.Simplex
open Cslib.Algorithms.Lean.MarkovDecision.Simplex.KLRegularizedImprovement

namespace CSLibExtTest.Algorithms.Lean.MDP.KLRegularizedImprovement

/-- On a finite type of actions, `klRow μ ν` is the divergence of the laws of `μ` and `ν` when
`μ` vanishes where `ν` does. -/
theorem ofReal_klRow (μ ν : StdSimplex ℝ Bool) (h : ∀ a, ν.weights a = 0 → μ.weights a = 0) :
    ENNReal.ofReal (klRow μ ν) =
      klDiv (Cslib.MachineLearning.GraphicalModels.stdSimplexMeasure μ)
        (Cslib.MachineLearning.GraphicalModels.stdSimplexMeasure ν) := by
  rw [klDiv_stdSimplexMeasure]
  split_ifs
  rfl

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

omit [Fintype S] [DecidableEq S] in
/-- The tilted policy vanishes where the policy does. -/
theorem tilted_prob_eq_zero (π : StochasticPolicy S A) (Q : S → A → ℝ) (β : ℝ) (s : S) (a : A)
    (h : π.prob s a = 0) : (tilted π Q β).prob s a = 0 := by
  change (tilted π Q β s).weights a = 0
  unfold tilted
  rw [StdSimplex.ofWeights_weights, h, zero_mul, zero_div]

omit [Fintype S] [DecidableEq S] in
/-- The divergence of `μ` from `ν` is nonnegative when `μ` vanishes where `ν` does. -/
theorem klRow_nonneg (μ ν : StdSimplex ℝ A) (h : ∀ a, ν.weights a = 0 → μ.weights a = 0) :
    0 ≤ klRow μ ν := by
  have := MathlibExt.InformationTheory.Pinsker.csiszar_kullback_pinsker_of_support _ _
    (fun a => μ.weights_nonneg a) (fun a => ν.weights_nonneg a) μ.total_of_fintype
    ν.total_of_fintype h
  unfold klRow MathlibExt.GameTheory.ImplicitMultiplicativeWeights.kl
  nlinarith [sq_nonneg (∑ a, |μ.weights a - ν.weights a|)]

/-- **One state.** For an MDP with a single state, the occupancy is `1` and the exact gain is the
gain of a single regularized step. -/
theorem one_state_gain (M : MDP Unit A ℝ) {γ β : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hβ : 0 < β) (π π' : StochasticPolicy Unit A) (Q : Unit → A → ℝ)
    (hac : ∀ s a, π.prob s a = 0 → π'.prob s a = 0) :
    stochValue M γ hM hγ0 hγ1 π' () - stochValue M γ hM hγ0 hγ1 π () =
      (1 - γ)⁻¹ * (β * klRow (π' ()) (π ()) + β * klRow (π ()) (tilted π Q β ()) -
        β * klRow (π' ()) (tilted π Q β ()) +
        ∑ a, (π'.prob () a - π.prob () a) * (stochQValue hM hγ0 hγ1 π () a - Q () a)) := by
  rw [(kl_improvement_exact hM hγ0 hγ1 hβ π π' Q ()).2.1 hac]
  have hd : occupancy hM hγ0 hγ1 π' () () = 1 := by
    have := sum_occupancy hM hγ0 hγ1 π' ()
    rwa [Fintype.sum_unique] at this
  rw [Fintype.sum_unique, PUnit.default_eq_unit, hd, one_mul]

/-- **Exact action values.** The tilted step `π̂ ∝ π e^{Q^π/β}` never decreases the value. -/
theorem tilted_step_mono (M : MDP S A ℝ) {γ β : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hβ : 0 < β) (π : StochasticPolicy S A) (s₀ : S) :
    stochValue M γ hM hγ0 hγ1 π s₀ ≤
      stochValue M γ hM hγ0 hγ1 (tilted π (stochQValue hM hγ0 hγ1 π) β) s₀ := by
  have hopt := (kl_improvement_exact hM hγ0 hγ1 hβ π π (stochQValue hM hγ0 hγ1 π) s₀).1
  have h := (kl_improvement_approx hM hγ0 hγ1 (β := β) π (tilted π (stochQValue hM hγ0 hγ1 π) β)
    (stochQValue hM hγ0 hγ1 π) (fun _ => 0) (ε := 0) (fun s a => by rw [sub_self, abs_zero])
    (fun _ s a => tilted_prob_eq_zero π _ β s a)
    (fun s μ hμ => by rw [add_zero]; exact hopt s μ hμ) s₀).1
  have h0 : 0 ≤ (1 - γ)⁻¹ * ∑ s, occupancy hM hγ0 hγ1 (tilted π (stochQValue hM hγ0 hγ1 π) β)
      s₀ s * (β * klRow (tilted π (stochQValue hM hγ0 hγ1 π) β s) (π s) -
        (fun _ => (0 : ℝ)) s - 2 * 0) := by
    refine mul_nonneg (inv_nonneg.2 (by linarith)) (sum_nonneg fun s _ => mul_nonneg
      (occupancy_nonneg hM hγ0 hγ1 _ s₀ s) ?_)
    have := klRow_nonneg (tilted π (stochQValue hM hγ0 hγ1 π) β s) (π s) fun a h =>
      tilted_prob_eq_zero π _ β s a h
    simp only [mul_zero, sub_zero]
    positivity
  linarith

/-- **An error in the action values.** With `β = 1` and action values within `1/10` of `Q^π`,
the tilted step loses at most `(1 - γ)⁻¹ / 400`: the bound `ε²/(4β) = 1/400` is used, not
`2ε = 1/5`. -/
theorem tilted_step_error (M : MDP S A ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π : StochasticPolicy S A) (Q : S → A → ℝ)
    (hQ : ∀ s a, |Q s a - stochQValue hM hγ0 hγ1 π s a| ≤ 1 / 10) (s₀ : S) :
    -((1 - γ)⁻¹ * (1 / 400)) ≤
      stochValue M γ hM hγ0 hγ1 (tilted π Q 1) s₀ - stochValue M γ hM hγ0 hγ1 π s₀ := by
  have h := (kl_improvement_exact hM hγ0 hγ1 one_pos π π Q s₀).2.2.2 (1 / 10) hQ
  have hmin : min (2 * (1 / 10 : ℝ)) ((1 / 10) ^ 2 / (4 * 1)) = 1 / 400 := by
    norm_num [min_def]
  rwa [hmin] at h

/-- **No regularization.** For `β = 0` no condition on the supports is needed: a policy `π'` whose
mean of `Q̂` is, in every state, within `δ` of the best action that `π` plays, with
`|Q̂ - Q^π| ≤ ε`, loses at most `(1 - γ)⁻¹ (δ + 2ε)`. -/
theorem greedy_step_error (M : MDP S A ℝ) {γ δ ε : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π π' : StochasticPolicy S A) (Q : S → A → ℝ)
    (hQ : ∀ s a, |Q s a - stochQValue hM hγ0 hγ1 π s a| ≤ ε)
    (hopt : ∀ s (μ : StdSimplex ℝ A), (∀ a, π.prob s a = 0 → μ.weights a = 0) →
      ∑ a, μ.weights a * Q s a ≤ ∑ a, π'.prob s a * Q s a + δ) (s₀ : S) :
    -((1 - γ)⁻¹ * (δ + 2 * ε)) ≤
      stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀ := by
  have h := (kl_improvement_approx hM hγ0 hγ1 (β := 0) π π' Q (fun _ => δ) hQ
    (fun h => absurd h (lt_irrefl 0)) (fun s μ hμ => by simpa using hopt s μ hμ) s₀).1
  have hd := sum_occupancy hM hγ0 hγ1 π' s₀
  simp only [zero_mul, zero_sub, ← sum_mul, hd, one_mul] at h
  linarith

/-- **An approximate maximizer.** With `β = 1`, `|Q̂ - Q^π| ≤ 1/10` and a step within `δ = 1/200`
of the best regularized value in every state, the loss is at most
`(1 - γ)⁻¹ (δ + ε²/2) = (1 - γ)⁻¹ / 100`. -/
theorem approximate_step_error (M : MDP S A ℝ) {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (π π' : StochasticPolicy S A) (Q : S → A → ℝ)
    (hQ : ∀ s a, |Q s a - stochQValue hM hγ0 hγ1 π s a| ≤ 1 / 10)
    (hac : ∀ s a, π.prob s a = 0 → π'.prob s a = 0)
    (hopt : ∀ s (μ : StdSimplex ℝ A), (∀ a, π.prob s a = 0 → μ.weights a = 0) →
      ∑ a, μ.weights a * Q s a - 1 * klRow μ (π s) ≤
        ∑ a, π'.prob s a * Q s a - 1 * klRow (π' s) (π s) + 1 / 200) (s₀ : S) :
    -((1 - γ)⁻¹ * (1 / 100)) ≤
      stochValue M γ hM hγ0 hγ1 π' s₀ - stochValue M γ hM hγ0 hγ1 π s₀ := by
  have h := ((kl_improvement_approx hM hγ0 hγ1 (β := 1) π π' Q (fun _ => 1 / 200) hQ
    (fun _ => hac) hopt s₀).2 one_pos).2
  have hd := sum_occupancy hM hγ0 hγ1 π' s₀
  have hmin : min (2 * (1 / 10 : ℝ)) ((1 / 10) ^ 2 / (2 * 1)) = 1 / 200 := by norm_num [min_def]
  rw [hmin, ← sum_mul, hd, one_mul] at h
  norm_num at h ⊢
  linarith

end CSLibExtTest.Algorithms.Lean.MDP.KLRegularizedImprovement
