/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.MinimaxWeightAndQLearning

/-!
# Tests for minimax weight and Q-function learning

* Under coverage the density ratio gives the exact return: its weight estimate is $R_\pi$, from
  the two identities of the weight loss.
* Over the empty class of discriminators the worst squared violation is $0$.
* The combined estimate at $q = Q^\pi$ and $w = 0$ is the exact return.
* The worst loss is $0$ at the density ratio, under coverage, and at $Q^\pi$.
* A constant function $q$ of value $R_\pi/(1 - \gamma)$ also has the loss $0$ at the density ratio.
* A constant weight whose estimate is $R_\pi$ has the loss $0$ at $Q^\pi$.

All examples but the second assume a stochastic finite Markov decision process,
$0 \le \gamma < 1$ and a row-stochastic target policy; the first, the fourth and the sixth also data
weights that vanish only where the occupancy vanishes, the sixth that the initial weights add up to
$1$, and the last that the constant weight has the exact return as its estimate.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.MinimaxWeightAndQLearning

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.MinimaxLearning

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S]

/-- Under coverage the density ratio gives the exact return. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) :
    weightValue M d (offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d) =
      (1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s := by
  have h1 := weightLoss_qValue hM hγ0 hγ1 hπ μ d (offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d)
  have h2 := weightLoss_offPolicyDensityRatio hM hγ0 hγ1 hπ hcover
    (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2)
  linarith

/-- Over the empty class of discriminators the worst squared violation is $0$. -/
example (L : ℕ → ℕ → ℝ) (a : ℕ) : worstSq L ∅ a = 0 := by
  simp [worstSq]

/-- The combined estimate is exact at the action value of the target policy, for every weight. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) (μ : S → ℝ) (d : S × A → ℝ) :
    combinedEstimate M γ π μ d 0
        (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) =
      (1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s :=
  combinedEstimate_qValue hM hγ0 hγ1 hπ μ d 0

/-- Under coverage the worst weight loss at the density ratio is $0$, over every class. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) {μ : S → ℝ} {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) (F : Set (S × A → ℝ)) :
    ⨆ f ∈ F, ENNReal.ofReal
      |weightLoss M γ π μ d (offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d) f| = 0 := by
  simp [weightLoss_offPolicyDensityRatio hM hγ0 hγ1 hπ hcover]

/-- The worst Q-function loss at the action value of the target policy is $0$, over every class. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) (d : S × A → ℝ) (G : Set (S × A → ℝ)) :
    ⨆ g ∈ G, ENNReal.ofReal |qLoss M γ π d
      (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) g| = 0 := by
  simp [qLoss_qValue hM hγ0 hγ1 hπ]

/-- Under coverage a constant function has the loss $0$ at the density ratio. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) {μ : S → ℝ} (hμ : ∑ s, μ s = 1) {d : S × A → ℝ}
    (hcover : ∀ p, d p = 0 → occupancy M γ hM hγ0 hγ1 π hπ μ p = 0) :
    qLoss M γ π d (fun _ => ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s)
      (offPolicyDensityRatio M γ hM hγ0 hγ1 π hπ μ d) = 0 := by
  rw [qLoss_offPolicyDensityRatio hM hγ0 hγ1 hπ hcover, qValueEstimate]
  simp only [policyAverage, ← Finset.sum_mul, hπ.2, one_mul, hμ, sub_self]

/-- A constant weight whose estimate is the exact return has the loss $0$ at the action value. -/
example {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A → ℝ} (hπ : IsRowStochastic π) (μ : S → ℝ) (d : S × A → ℝ) {c : ℝ}
    (hc : weightValue M d (fun _ => c) =
      (1 - γ) * ∑ s, μ s * stochPolicyValue M γ hM hγ0 hγ1 π hπ s) :
    weightLoss M γ π μ d (fun _ => c)
      (fun p => qValue M γ (stochPolicyValue M γ hM hγ0 hγ1 π hπ) p.1 p.2) = 0 := by
  rw [weightLoss_qValue hM hγ0 hγ1 hπ, hc, sub_self]

end CSLibExtTest.Algorithms.Lean.MDP.MinimaxWeightAndQLearning
