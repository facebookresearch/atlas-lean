/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym

/-!
# Soft policy improvement

For a finite discounted Markov decision process, a reference policy `π_ref` and a temperature
`τ > 0`, the KL-regularized value `V^π_τ` of a stochastic policy `π` (`klRegularizedValue`) is
the value of the Markov reward process of `π` whose reward in a state `s` is the expected reward
minus `τ KL(π(· | s) ‖ π_ref(· | s))`. The soft (KL-regularized) policy improvement of `π`
(`softImprove`) is, in each state `s`, the tilted policy
`π'(a | s) ∝ π_ref(a | s) exp (Q^π_τ(s, a) / τ)` (`KLRegularizedReward.optimalPolicy`) at the
regularized action values `Q^π_τ(s, a) = r(s, a) + γ ∑ s', P(s' | s, a) V^π_τ(s')`.
`soft_policy_improvement` shows that this step does not decrease the regularized value in any
state, and that it leaves the value unchanged exactly when `π' = π`.

## Implementation notes

In a state `s`, `∑ a, σ(a | s) Q^π_τ(s, a) - τ KL(σ(· | s) ‖ π_ref(· | s))` is the objective
`KLRegularizedReward.promptObjective` at the prompt `s` for the reward `Q^π_τ`. It is at most its
value at `π'(· | s)`, with equality only at `π'(· | s)` (`KLRegularizedReward.promptObjective_le`
and `KLRegularizedReward.promptObjective_eq_iff`), and at `σ = π` it is `V^π_τ(s)`, by the
Bellman equation of `π` (`mrpValue_eq`). So the regularized Bellman operator of `π'` maps `V^π_τ`
above itself, and `le_mrpValue` gives `V^π_τ ≤ V^{π'}_τ`. If the two values are equal, the
Bellman equation of `π'` makes `π(· | s)` a maximizer in every state, so `π = π'`. The divergence
is written as the finite sum `∑ a, π(a | s) log (π(a | s) / π_ref(a | s))`, which is the
Kullback–Leibler divergence when `π(· | s)` charges only actions that `π_ref(· | s)` charges.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read;
  unverified), for the case `γ = 0`.
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified), for the case `γ = 0`.
* T. Haarnoja, A. Zhou, P. Abbeel and S. Levine, *Soft Actor-Critic: Off-Policy Maximum Entropy
  Deep Reinforcement Learning with a Stochastic Actor*, Proceedings of the 35th International
  Conference on Machine Learning (ICML), 2018 (not read; unverified), as background.
* M. Geist, B. Scherrer and O. Pietquin, *A Theory of Regularized Markov Decision Processes*,
  Proceedings of the 36th International Conference on Machine Learning (ICML), 2019 (not read;
  unverified), as background.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open StochasticPolicy Cslib.MachineLearning.KLRegularizedReward

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

-- The KL-regularized value of a stochastic policy `π`, with reference policy `π_ref` and
-- temperature `τ`: the value of the Markov reward process of `π` whose reward in a state `s` is
-- `∑ a, π(a | s) r(s, a) - τ ∑ a, π(a | s) log (π(a | s) / π_ref(a | s))`. The last sum is
-- `KL(π(· | s) ‖ π_ref(· | s))` when `π(· | s)` charges only actions that `π_ref(· | s)` charges.
noncomputable def klRegularizedValue (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (πref : S → PMF A) (τ : ℝ) (π : StochasticPolicy S A) : S → ℝ :=
  mrpValue (policyKernel M π) (policyKernel_mem hM π) hγ0 hγ1 fun s =>
    policyReward M π s - τ * ∑ a, π.prob s a * Real.log (π.prob s a / (πref s a).toReal)

-- The soft policy improvement of `π`: in each state `s`, the tilted policy `optimalPolicy` at the
-- reward `(s, a) ↦ qValue M γ V s a`, with `V` the KL-regularized value of `π`, and temperature
-- `τ`.
noncomputable def softImprove (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (πref : S → PMF A) (τ : ℝ) (π : StochasticPolicy S A) :
    StochasticPolicy S A := fun s =>
  { weights := Finsupp.equivFunOnFinite.symm fun a =>
      (optimalPolicy (fun p : S × A => qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ π)
        p.1 p.2) πref τ s a).toReal
    nonneg := fun a => by simp
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simpa using MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _ }

-- The action probabilities of the soft policy improvement.
theorem softImprove_prob (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (πref : S → PMF A)
    (τ : ℝ) (π : StochasticPolicy S A) (s : S) (a : A) :
    (softImprove M γ hM hγ0 hγ1 πref τ π).prob s a =
      (optimalPolicy (fun p : S × A => qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ π)
        p.1 p.2) πref τ s a).toReal := by
  simp [softImprove, StochasticPolicy.prob]

-- In a state `s`, for a law `δ` on the actions that charges only actions that `π_ref(· | s)`
-- charges, `∑ a, δ(a) r(s, a) - τ ∑ a, δ(a) log (δ(a) / π_ref(a | s))` is the objective at the
-- prompt `s`.
omit [Fintype S] [DecidableEq S] in
private theorem coe_sum_sub_eq_promptObjective [MeasurableSpace A] [MeasurableSingletonClass A]
    (r : S × A → ℝ) (πref : S → PMF A) (τ : ℝ) (s : S) {δ : PMF A}
    (hδ : ∀ a, πref s a = 0 → δ a = 0) :
    ((∑ a, (δ a).toReal * r (s, a) -
        τ * ∑ a, (δ a).toReal * Real.log ((δ a).toReal / (πref s a).toReal) : ℝ) : EReal) =
      promptObjective r πref τ s δ :=
  (promptObjective_eq_coe r πref τ s (PMF.toMeasure_absolutelyContinuous_iff.2 fun a ha =>
    (PMF.mem_support_iff _ _).2 fun h0 => (PMF.mem_support_iff _ _).1 ha (hδ a h0))).symm

-- The law of `π(· | s)` on the actions.
private noncomputable def lawAt (π : StochasticPolicy S A) (s : S) : PMF A :=
  PMF.ofFintype (fun a => ENNReal.ofReal (π.prob s a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => π.prob_nonneg s a, π.sum_prob,
      ENNReal.ofReal_one])

omit [Fintype S] [DecidableEq S] in
private theorem lawAt_toReal (π : StochasticPolicy S A) (s : S) (a : A) :
    (lawAt π s a).toReal = π.prob s a := by
  rw [lawAt, PMF.ofFintype_apply, ENNReal.toReal_ofReal (π.prob_nonneg s a)]

/-- **Soft policy improvement.** Let $M$ be a Markov decision process with a finite set of states
$S$, a finite set of actions $A$, real rewards $r(s, a)$ and transition probabilities
$P(s' \mid s, a)$ that are nonnegative and sum to $1$ over $s'$, and let $0 \le \gamma < 1$. Let
$\pi_{\mathrm{ref}}$ be a reference policy, assigning to each state $s$ a probability mass function
$\pi_{\mathrm{ref}}(\cdot \mid s)$ on $A$, and let $\tau > 0$. For a stochastic policy $\sigma$
with $\sigma(a \mid s) = 0$ whenever $\pi_{\mathrm{ref}}(a \mid s) = 0$, its KL-regularized value
$V^\sigma_\tau$ is the unique function on the states with

$$V^\sigma_\tau(s) = \sum_a \sigma(a \mid s) \Bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\,
  V^\sigma_\tau(s')\Bigr) - \tau\, \mathrm{KL}\bigl(\sigma(\cdot \mid s) \,\|\,
  \pi_{\mathrm{ref}}(\cdot \mid s)\bigr)$$

for every state $s$, where
$\mathrm{KL}(\sigma(\cdot \mid s) \,\|\, \pi_{\mathrm{ref}}(\cdot \mid s)) = \sum_a \sigma(a \mid s)
\log(\sigma(a \mid s) / \pi_{\mathrm{ref}}(a \mid s))$ is the Kullback–Leibler divergence, terms
with $\sigma(a \mid s) = 0$ being $0$. Let $\pi$ be such a policy, let
$Q(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\pi_\tau(s')$, and let $\pi'$ be the
policy with

$$\pi'(a \mid s) = \frac{\pi_{\mathrm{ref}}(a \mid s)\, e^{Q(s, a) / \tau}}
  {\sum_b \pi_{\mathrm{ref}}(b \mid s)\, e^{Q(s, b) / \tau}}.$$

Then:

1. $V^\pi_\tau(s) \le V^{\pi'}_\tau(s)$ for every state $s$;
2. $V^{\pi'}_\tau = V^\pi_\tau$ if and only if $\pi' = \pi$.

Source: derived here, except that with $\gamma = 0$ the statement is the optimality of the tilted
policy at each state, which is R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and
C. Finn, *Direct Preference Optimization: Your Language Model is Secretly a Reward Model*,
NeurIPS 2023, Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary
material (not read; unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo,
D. Calandriello, M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning
from Human Preferences*, AISTATS 2024, Appendix A.1 (not read; unverified). Background:
T. Haarnoja, A. Zhou, P. Abbeel and S. Levine, *Soft Actor-Critic: Off-Policy Maximum Entropy
Deep Reinforcement Learning with a Stochastic Actor*, Proceedings of the 35th International
Conference on Machine Learning (ICML), 2018 (not read; unverified); M. Geist, B. Scherrer and
O. Pietquin, *A Theory of Regularized Markov Decision Processes*, Proceedings of the 36th
International Conference on Machine Learning (ICML), 2019 (not read; unverified). -/
theorem soft_policy_improvement (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) (π : StochasticPolicy S A)
    (hπ : ∀ s a, πref s a = 0 → π.prob s a = 0) :
    klRegularizedValue M γ hM hγ0 hγ1 πref τ π ≤
        klRegularizedValue M γ hM hγ0 hγ1 πref τ (softImprove M γ hM hγ0 hγ1 πref τ π) ∧
      (klRegularizedValue M γ hM hγ0 hγ1 πref τ (softImprove M γ hM hγ0 hγ1 πref τ π) =
          klRegularizedValue M γ hM hγ0 hγ1 πref τ π ↔
        softImprove M γ hM hγ0 hγ1 πref τ π = π) := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  set V := klRegularizedValue M γ hM hγ0 hγ1 πref τ π with hV
  set r : S × A → ℝ := fun p => qValue M γ V p.1 p.2 with hr
  set π' := softImprove M γ hM hγ0 hγ1 πref τ π with hπ'
  have hπ'prob : ∀ s a, π'.prob s a = (optimalPolicy r πref τ s a).toReal :=
    softImprove_prob hM hγ0 hγ1 πref τ π
  -- The regularized Bellman update of a policy `σ` against `V`, through its action values.
  have hupd : ∀ (σ : StochasticPolicy S A) (s : S),
      (policyReward M σ s - τ * ∑ a, σ.prob s a * Real.log (σ.prob s a / (πref s a).toReal)) +
          γ * ∑ s', policyKernel M σ s s' * V s' =
        ∑ a, σ.prob s a * r (s, a) -
          τ * ∑ a, σ.prob s a * Real.log (σ.prob s a / (πref s a).toReal) := by
    intro σ s
    rw [show ∑ a, σ.prob s a * r (s, a) = ∑ a, σ.prob s a * qValue M γ V s a from rfl,
      sum_prob_mul_qValue]
    ring
  -- At `π`, the update is `V`, and it is the objective of `π(· | s)`.
  have hπobj : ∀ s, ((V s : ℝ) : EReal) = promptObjective r πref τ s (lawAt π s) := by
    intro s
    have hb := mrpValue_eq (policyKernel_mem hM π) hγ0 hγ1
      (fun s => policyReward M π s -
        τ * ∑ a, π.prob s a * Real.log (π.prob s a / (πref s a).toReal)) s
    rw [← coe_sum_sub_eq_promptObjective r πref τ s fun a ha => by
      rw [lawAt, PMF.ofFintype_apply, hπ s a ha, ENNReal.ofReal_zero]]
    simp only [lawAt_toReal]
    rw [← hupd π s]
    exact congrArg _ hb
  -- At `π'`, the update is `τ log Z(s)`, the largest objective.
  have hπ'obj : ∀ s, ((∑ a, π'.prob s a * r (s, a) -
      τ * ∑ a, π'.prob s a * Real.log (π'.prob s a / (πref s a).toReal) : ℝ) : EReal) =
        ((τ * Real.log (partitionFunction r πref τ s) : ℝ) : EReal) := by
    intro s
    simp only [hπ'prob]
    rw [coe_sum_sub_eq_promptObjective r πref τ s fun a ha =>
      (optimalPolicy_eq_zero_iff r πref τ s a).2 ha]
    exact (promptObjective_eq_iff r πref hτ s _).2 rfl
  have hstep : ∀ s, V s ≤ ∑ a, π'.prob s a * r (s, a) -
      τ * ∑ a, π'.prob s a * Real.log (π'.prob s a / (πref s a).toReal) := by
    intro s
    rw [← EReal.coe_le_coe_iff, hπobj, hπ'obj]
    exact promptObjective_le r πref hτ s _
  refine ⟨le_mrpValue (policyKernel_mem hM π') hγ0 hγ1 fun s => by rw [hupd π' s]; exact hstep s,
    fun h => ?_, fun h => by rw [h]⟩
  -- If the values agree, `π(· | s)` attains the largest objective in every state.
  have heq : ∀ s, lawAt π s = optimalPolicy r πref τ s := by
    intro s
    have hb : klRegularizedValue M γ hM hγ0 hγ1 πref τ π' s =
        (policyReward M π' s -
          τ * ∑ a, π'.prob s a * Real.log (π'.prob s a / (πref s a).toReal)) +
          γ * ∑ s', policyKernel M π' s s' * klRegularizedValue M γ hM hγ0 hγ1 πref τ π' s' :=
      mrpValue_eq (policyKernel_mem hM π') hγ0 hγ1 _ s
    rw [h, hupd π' s] at hb
    refine (promptObjective_eq_iff r πref hτ s _).1 ?_
    rw [← hπobj, ← hπ'obj, hb]
  funext s
  ext a
  change π'.prob s a = π.prob s a
  rw [hπ'prob, ← heq, lawAt_toReal]

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
