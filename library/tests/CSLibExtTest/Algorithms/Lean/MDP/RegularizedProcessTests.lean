/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.RegularizedProcess
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits

/-!
# Tests for Markov decision processes with a regularizer

* No regularizer: the fixed point of the regularized Bellman operator is the optimal value.
* Entropy: for $\Omega_x(p) = \tau \sum_a p(a) \log p(a)$ with $\tau > 0$, the regularized Bellman
  operator is the soft maximum $\tau \log \sum_a e^{q_V(x, a)/\tau}$, through the Gibbs
  variational formula.
* One state, two actions with rewards $1$ and $0$, $\gamma = 1/2$ and
  $\Omega(p) = \sum_a p(a)^2$: the regularized optimal value is $1/4$, and the policy that
  chooses the first action with probability $3/4$ attains it.
-/

open Finset Convexity Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.Simplex
  Cslib.Algorithms.Lean.MarkovDecision.Simplex.Regularized

namespace CSLibExtTest.Algorithms.Lean.MDP.RegularizedProcess

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

omit [Fintype S] [DecidableEq S] [Nonempty A] in
-- The weights of a probability vector sum to one.
private lemma sum_weights (p : StdSimplex ℝ A) : ∑ a, p.weights a = 1 := by
  have h := p.total
  rwa [Finsupp.sum_fintype _ _ (by simp)] at h

/-- **No regularizer.** With $\Omega = 0$, the optimal value is a fixed point of the regularized
Bellman operator, and it is the only one. -/
theorem zero_regularizer {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    regBellman M γ (fun _ _ => 0) (optimalValue M γ hM hγ0 hγ1) =
        optimalValue M γ hM hγ0 hγ1 ∧
      ∀ V, regBellman M γ (fun _ _ => 0) V = V → V = optimalValue M γ hM hγ0 hγ1 := by
  have hΩ : ∀ _ : S, ContinuousOn (fun _ : A → ℝ => (0 : ℝ))
      (Set.range fun p : StdSimplex ℝ A => ⇑p.weights) := fun _ => continuousOn_const
  have hfix : ∀ V, regBellman M γ (fun _ _ => 0) V = V → V = optimalValue M γ hM hγ0 hγ1 := by
    intro V hV
    have h := ((regularized_optimality hM hγ0 hγ1 hΩ hV).2.2.2.2.1 0 0
      (fun _ _ => ⟨le_rfl, le_rfl⟩)).1
    funext s
    have hs := h s
    simp only [zero_div, sub_zero] at hs
    exact le_antisymm hs.2 hs.1
  obtain ⟨V, hV, -⟩ := (regularized_bellman_operator hM hγ0 hγ1 hΩ).2.2.2.1
  have hVs := hfix V hV
  refine ⟨?_, hfix⟩
  rw [← hVs]
  exact hV

omit [DecidableEq S] in
/-- **Entropy regularizer.** For $\tau > 0$ and $\Omega_x(p) = \tau \sum_a p(a) \log p(a)$, the
regularized Bellman operator is the soft maximum:
$T_\Omega V(x) = \tau \log \sum_a e^{q_V(x, a)/\tau}$. -/
theorem entropy_soft_max {M : MDP S A ℝ} {γ τ : ℝ} (hτ : 0 < τ) (V : S → ℝ) (s : S) :
    regBellman M γ (fun _ p => τ * ∑ a, p a * Real.log (p a)) V s =
      τ * Real.logSumExp (fun a => qValue M γ V s a / τ) := by
  set q := qValue M γ V s with hq
  set z : A → ℝ := fun a => q a / τ with hz
  have hcost : ∀ w : A → ℝ, ∑ a, w a * q a - τ * ∑ a, w a * Real.log (w a) =
      -Real.entropyRegularizedCost τ (fun a => -q a) w := by
    intro w
    simp only [Real.entropyRegularizedCost, sum_add_distrib, ← mul_sum, mul_neg,
      sum_neg_distrib]
    ring
  have hz' : (fun i => -(fun a => -q a) i / τ) = z := by
    funext i
    simp [hz]
  have hval : Real.entropyRegularizedCost τ (fun a => -q a) (Real.softmax z) =
      -(τ * Real.logSumExp z) := by
    have e : ∀ i, Real.softmax z i * -q i + τ * (Real.softmax z i * Real.log (Real.softmax z i)) =
        -(τ * Real.logSumExp z) * Real.softmax z i := by
      intro i
      rw [Real.log_softmax]
      simp only [hz]
      field_simp
      ring
    simp only [Real.entropyRegularizedCost]
    rw [sum_congr rfl fun i _ => e i, ← mul_sum, Real.sum_softmax, mul_one]
  have key : ∀ p : StdSimplex ℝ A,
      ∑ a, p.weights a * q a - τ * ∑ a, p.weights a * Real.log (p.weights a) ≤
        τ * Real.logSumExp z := by
    intro p
    have h := (Real.softmax_minimizes_entropyRegularizedCost hτ (fun a => -q a) (⇑p.weights)
      (fun a => p.weights_nonneg a) (sum_weights p)).1
    rw [hz', hval] at h
    rw [hcost]
    linarith
  have hsoft : ∑ a, (Real.softmaxDist z).weights a * q a -
      τ * ∑ a, (Real.softmaxDist z).weights a * Real.log ((Real.softmaxDist z).weights a) =
        τ * Real.logSumExp z := by
    simp only [Real.softmaxDist_weights]
    rw [hcost, hval, neg_neg]
  have : Nonempty (StdSimplex ℝ A) := ⟨StdSimplex.single (Classical.arbitrary A)⟩
  simp only [regBellman]
  exact le_antisymm (ciSup_le key)
    (le_ciSup_of_le ⟨_, by rintro _ ⟨p, rfl⟩; exact key p⟩ (Real.softmaxDist z) hsoft.ge)

/-- The process with one state and two actions, `true` with reward `1` and `false` with
reward `0`. -/
def twoActions : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

/-- The process with two actions is stochastic. -/
theorem twoActions_stochastic : twoActions.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [twoActions]⟩

/-- The policy that chooses `true` with probability `3/4`. -/
noncomputable def threeQuarters : StochasticPolicy Unit Bool :=
  StochasticPolicy.mix (1 / 4) (by norm_num) (by norm_num)
    (StochasticPolicy.ofDet fun _ => true) (StochasticPolicy.ofDet fun _ => false)

/-- **One state, two actions, quadratic regularizer.** For the process with one state and two
actions with rewards $1$ and $0$, $\gamma = 1/2$ and $\Omega(p) = \sum_a p(a)^2$, the constant
$1/4$ is the fixed point of the regularized Bellman operator, and the policy that chooses the
first action with probability $3/4$ has regularized value $1/4$. -/
theorem quadratic_one_state :
    regBellman twoActions (1 / 2) (fun _ p => ∑ a, p a ^ 2) (fun _ => 1 / 4) = (fun _ => 1 / 4) ∧
      regValue twoActions (1 / 2) twoActions_stochastic (by norm_num) (by norm_num)
        (fun _ p => ∑ a, p a ^ 2) threeQuarters = fun _ => 1 / 4 := by
  have hobj : ∀ p : StdSimplex ℝ Bool,
      ∑ a, p.weights a * qValue twoActions (1 / 2) (fun _ => 1 / 4) () a -
          ∑ a, p.weights a ^ 2 ≤ 1 / 4 := by
    intro p
    have h1 := sum_weights p
    simp only [Fintype.sum_bool] at h1 ⊢
    simp only [qValue, twoActions, Fintype.univ_unit, sum_singleton, ↓reduceIte,
      Bool.false_eq_true]
    have hf : p.weights false = 1 - p.weights true := by linarith
    rw [hf]
    nlinarith [sq_nonneg (p.weights true - 3 / 4)]
  have hw : ∀ a, (threeQuarters ()).weights a = if a then 3 / 4 else 1 / 4 := by
    intro a
    have h := StochasticPolicy.mix_prob (1 / 4) (by norm_num) (by norm_num)
      (StochasticPolicy.ofDet fun _ => true) (StochasticPolicy.ofDet fun _ => false) () a
    simp only [StochasticPolicy.ofDet_prob] at h
    change (threeQuarters).prob () a = _
    rw [threeQuarters, h]
    cases a <;> norm_num
  have hpi : ∑ a, (threeQuarters ()).weights a *
        qValue twoActions (1 / 2) (fun _ => 1 / 4) () a -
      ∑ a, (threeQuarters ()).weights a ^ 2 = 1 / 4 := by
    simp only [Fintype.sum_bool, hw, qValue, twoActions, Fintype.univ_unit, sum_singleton,
      ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hfix : regBellman twoActions (1 / 2) (fun _ p => ∑ a, p a ^ 2) (fun _ => 1 / 4) =
      (fun _ => 1 / 4) := by
    funext s
    have : Nonempty (StdSimplex ℝ Bool) := ⟨StdSimplex.single true⟩
    simp only [regBellman]
    exact le_antisymm (ciSup_le hobj)
      (le_ciSup_of_le ⟨_, by rintro _ ⟨p, rfl⟩; exact hobj p⟩ (threeQuarters ()) hpi.ge)
  refine ⟨hfix, ?_⟩
  have hΩ : ∀ _ : Unit, ContinuousOn (fun p : Bool → ℝ => ∑ a, p a ^ 2)
      (Set.range fun p : StdSimplex ℝ Bool => ⇑p.weights) := fun _ =>
    (continuous_finsetSum _ fun a _ => (continuous_apply a).pow 2).continuousOn
  refine ((regularized_optimality twoActions_stochastic (by norm_num) (by norm_num) hΩ
    hfix).2.1 threeQuarters).2 fun s p => ?_
  have h := hobj p
  change _ ≤ ∑ a, (threeQuarters ()).weights a *
      qValue twoActions (1 / 2) (fun _ => 1 / 4) () a - ∑ a, (threeQuarters ()).weights a ^ 2
  rw [hpi]
  exact h

end CSLibExtTest.Algorithms.Lean.MDP.RegularizedProcess
