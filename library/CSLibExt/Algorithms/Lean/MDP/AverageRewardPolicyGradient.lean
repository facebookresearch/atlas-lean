/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyGradient
import MathlibExt.Probability.StationaryDistributionDerivative
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Policy gradient for the long-run average reward

For a finite Markov decision process and stationary stochastic policies, an evaluation of a policy
`π` is a number `g` and a function `h` on the states with `g + h = r_π + P_π h`, and `q(s, a) = r(s,
a) - g + ∑ y, P(s, a, y) h(y)` are the relative action values. The difference formula
(`average_reward_difference`) writes the average reward of any other policy `π'` under any of its
stationary distributions, minus `g`, as the stationary average of `∑ a, (π'(a | s) - π(a | s)) q(s,
a)`; in particular `g` is the average reward of every stationary distribution of `π`. For a family
`π_θ` differentiable at `θ₀` with unique stationary distribution `d_θ₀` there, any nearby stationary
selection `d_θ` converges to `d_θ₀`. An evaluation of `π_θ₀` exists, and for every such evaluation
the stationary average reward has derivative `∑ s, d_θ₀(s) ∑ a, q(s, a) Dπ(a | s)` at `θ₀`
(`average_reward_policy_gradient`). The convergence of the stationary distributions and the
existence of an evaluation are `MathlibExt.Probability.tendsto_stationary_of_eventually` and
`MathlibExt.Probability.exists_sub_mulVec_eq`.

## References

* R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy Gradient Methods for Reinforcement
  Learning with Function Approximation*, Advances in Neural Information Processing Systems 12, 1999,
  Section 1, Theorem 1, p. 1059, and appendix, pp. 1062–1063.
* [P. Marbach and J. N. Tsitsiklis, *Simulation-Based Optimization of Markov Reward Processes*, IEEE
  Transactions on Automatic Control 46(2), 191–209, 2001][marbach2001simulation], Sections II and
  VI.
* E. Even-Dar, S. M. Kakade and Y. Mansour, *Experts in a Markov Decision Process*, Advances in
  Neural Information Processing Systems 17, 2004, Section 3.1 and Lemma 7.
* X.-R. Cao and H.-F. Chen, *Perturbation Realization, Potentials, and Sensitivity Analysis of
  Markov Processes*, IEEE Transactions on Automatic Control 42(10), 1382–1393, 1997 (not read;
  unverified).
* S. Kakade and J. Langford, *Approximately Optimal Approximate Reinforcement Learning*, ICML 2002
  (not read; unverified).
* A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms*,
  monograph draft (rltheorybook.github.io), Lemma 1.16 (not read; unverified).
* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, Journal of Machine Learning Research 22, 2021,
  Lemma 3.2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Filter Topology StochasticPolicy Finset
open scoped Matrix

variable {S A E : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {M : MDP S A ℝ}

-- The policy average of the expected next value is the next value under the policy's chain.
private theorem sum_prob_mul_sum_prob (π : StochasticPolicy S A) (h : S → ℝ) (s : S) :
    ∑ a, π.prob s a * ∑ y, M.prob s a y * h y = ∑ y, policyKernel M π s y * h y := by
  simp only [policyKernel, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

-- Averaging the next value against a vector fixed by the chain gives back the average.
private theorem sum_mul_sum_of_fixed {P : Matrix S S ℝ} {d : S → ℝ}
    (hd : ∀ y, ∑ s, d s * P s y = d y) (h : S → ℝ) :
    ∑ s, d s * ∑ y, P s y * h y = ∑ y, d y * h y := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  exact sum_congr rfl fun y _ => by rw [hd y]

/-- **Reward difference from a policy evaluation and an invariant vector of mass one in a finite
decision process.** Let $M$ be a Markov decision process with a finite set of states $S$, a finite
set of actions $A$, real rewards $r(s, a)$ and real transition weights $P(s, a, y)$. For a
stochastic policy $\pi$, with action probabilities $\pi(a \mid s)$, write $P_\pi(s, y) = \sum_a
\pi(a \mid s) P(s, a, y)$ and $r_\pi(s) = \sum_a \pi(a \mid s) r(s, a)$. Let $g$ be a real number
and $h$ a real function on $S$ with $g + h(s) = r_\pi(s) + \sum_y P_\pi(s, y) h(y)$ for every state
$s$, and let $q(s, a) = r(s, a) - g + \sum_y P(s, a, y) h(y)$. Let $\pi'$ be a stochastic policy and
$d'$ a real function on $S$ with $\sum_s d'(s) = 1$ and $\sum_s d'(s) P_{\pi'}(s, y) = d'(y)$ for
every state $y$, for instance a stationary distribution of $\pi'$. Then

$$\sum_s d'(s) r_{\pi'}(s) - g
  = \sum_s d'(s) \sum_a \bigl(\pi'(a \mid s) - \pi(a \mid s)\bigr) q(s, a).$$

Moreover $\sum_s d(s) r_\pi(s) = g$ for every real function $d$ on $S$ with $\sum_s d(s) = 1$ and
$\sum_s d(s) P_\pi(s, y) = d(y)$ for every state $y$.

Source: Lemma 7 and its proof in E. Even-Dar, S. M. Kakade and Y. Mansour, *Experts in a Markov
Decision Process*, Advances in Neural Information Processing Systems 17, 2004, under the mixing
assumption of Section 3.1. Derived here: the extension to real transition weights, any evaluation
$(g,h)$ and any invariant vector $d'$ of mass one for the second policy. For stochastic transitions
with restarts at a state with probability $1-\gamma$, $0\le\gamma<1$, this gives the discounted
performance difference lemma after division by $1-\gamma$ (not formalized): S. Kakade and J.
Langford, *Approximately Optimal Approximate Reinforcement Learning*, ICML 2002 (not read;
unverified); A. Agarwal, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and
Algorithms*, monograph draft (rltheorybook.github.io), Lemma 1.16 (not read; unverified); A.
Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
Optimality, Approximation, and Distribution Shift*, Journal of Machine Learning Research 22, 2021,
Lemma 3.2 (not read; unverified). -/
theorem average_reward_difference {π : StochasticPolicy S A} {g : ℝ} {h : S → ℝ}
    (heval : ∀ s, g + h s = policyReward M π s + ∑ y, policyKernel M π s y * h y) :
    (∀ (π' : StochasticPolicy S A) (d : S → ℝ), ∑ s, d s = 1 →
      (∀ y, ∑ s, d s * policyKernel M π' s y = d y) →
      ∑ s, d s * policyReward M π' s - g =
        ∑ s, d s * ∑ a, (π'.prob s a - π.prob s a) *
          (M.reward s a - g + ∑ y, M.prob s a y * h y)) ∧
    ∀ d : S → ℝ, ∑ s, d s = 1 → (∀ y, ∑ s, d s * policyKernel M π s y = d y) →
      ∑ s, d s * policyReward M π s = g := by
  -- the policy average of `q` is `r_π' - g + P_π' h` for `π'`, and `h` for `π`
  have hq : ∀ (π' : StochasticPolicy S A) s,
      ∑ a, π'.prob s a * (M.reward s a - g + ∑ y, M.prob s a y * h y) =
        policyReward M π' s - g + ∑ y, policyKernel M π' s y * h y := fun π' s => by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_prob, one_mul,
      sum_prob_mul_sum_prob, policyReward]
  have hdiff : ∀ (π' : StochasticPolicy S A) (d : S → ℝ), ∑ s, d s = 1 →
      (∀ y, ∑ s, d s * policyKernel M π' s y = d y) →
      ∑ s, d s * policyReward M π' s - g =
        ∑ s, d s * ∑ a, (π'.prob s a - π.prob s a) *
          (M.reward s a - g + ∑ y, M.prob s a y * h y) := fun π' d hd1 hd => by
    simp only [sub_mul, sum_sub_distrib, hq]
    have hh : ∀ s, policyReward M π s - g + ∑ y, policyKernel M π s y * h y = h s := fun s => by
      linarith [heval s]
    simp only [hh, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, ← sum_mul, hd1, one_mul,
      sum_mul_sum_of_fixed hd]
    ring
  refine ⟨hdiff, fun d hd1 hd => ?_⟩
  have := hdiff π d hd1 hd
  simp only [sub_self, zero_mul, sum_const_zero, mul_zero] at this
  linarith

/-- **Average-reward gradient for differentiable policies in a finite Markov decision process with a
unique stationary distribution at the differentiation point.** Let $M$ be a Markov decision process
with a finite set of states $S$, a finite set of actions $A$, real rewards $r(s, a)$ and transition
probabilities $P(s, a, y)$, nonnegative and summing to one over $y$. Let $E$ be a real normed space
and $\theta \mapsto \pi_\theta$ a map from $E$ to stochastic policies, with action probabilities
$\pi_\theta(a \mid s)$, transition probabilities $P_\theta(s, y) = \sum_a \pi_\theta(a \mid s) P(s,
a, y)$ and rewards $r_\theta(s) = \sum_a \pi_\theta(a \mid s) r(s, a)$. Let $\theta_0 \in E$ be a
point at which every map $\theta \mapsto \pi_\theta(a \mid s)$ has a Fréchet derivative $D\pi(a \mid
s)$. For every $\theta$ in a neighbourhood of $\theta_0$ let $d_\theta$ be a stationary distribution
of $P_\theta$, chosen in any way: $d_\theta \ge 0$, $\sum_s d_\theta(s) = 1$ and $\sum_s d_\theta(s)
P_\theta(s, y) = d_\theta(y)$ for every state $y$. Assume that $d_{\theta_0}$ is the only stationary
distribution of $P_{\theta_0}$, and let $G(\theta) = \sum_s d_\theta(s) r_\theta(s)$ be the average
reward. Then $d_\theta$ tends to $d_{\theta_0}$ as $\theta$ tends to $\theta_0$, and there are a
real number $g$ and a real function $h$ on $S$ with $g + h(s) = r_{\theta_0}(s) + \sum_y
P_{\theta_0}(s, y) h(y)$ for every state $s$. For every such pair, with $q(s, a) = r(s, a) - g +
\sum_y P(s, a, y) h(y)$, the function $G$ has at $\theta_0$ the Fréchet derivative

$$DG(\theta_0) = \sum_s d_{\theta_0}(s) \sum_a q(s, a)\, D\pi(a \mid s).$$

Source: The average-reward gradient formula is Theorem 1 of R. S. Sutton, D. McAllester, S. Singh
and Y. Mansour, *Policy Gradient Methods for Reinforcement Learning with Function Approximation*,
Advances in Neural Information Processing Systems 12, 1999, p. 1059, under convergence to a common
stationary law from every initial state for each policy. It also follows from Proposition 1 of [P.
Marbach and J. N. Tsitsiklis, *Simulation-Based Optimization of Markov Reward Processes*, IEEE
Transactions on Automatic Control 46(2), 191–209, 2001][marbach2001simulation] and the
randomized-policy identities on p. 198 under their assumptions. For a proof of Proposition 1 they
refer to X.-R. Cao and H.-F. Chen, *Perturbation Realization, Potentials, and Sensitivity Analysis
of Markov Processes*, IEEE Transactions on Automatic Control 42(10), 1382–1393, 1997 (not read;
unverified). Derived here: the extension to Fréchet differentiation at one point of a real normed
space, assuming uniqueness there and allowing any nearby selection of stationary distributions, via
the difference identity and continuity. -/
theorem average_reward_policy_gradient (hM : M.Stochastic) {π : E → StochasticPolicy S A}
    {θ₀ : E} {D : S → A → E →L[ℝ] ℝ}
    (hD : ∀ s a, HasFDerivAt (fun θ => (π θ).prob s a) (D s a) θ₀) {d : E → S → ℝ}
    (hd : ∀ᶠ θ in 𝓝 θ₀, (∀ s, 0 ≤ d θ s) ∧ ∑ s, d θ s = 1 ∧
      ∀ y, ∑ s, d θ s * policyKernel M (π θ) s y = d θ y)
    (huniq : ∀ d' : S → ℝ, (∀ s, 0 ≤ d' s) → ∑ s, d' s = 1 →
      (∀ y, ∑ s, d' s * policyKernel M (π θ₀) s y = d' y) → d' = d θ₀) :
    Tendsto d (𝓝 θ₀) (𝓝 (d θ₀)) ∧
    (∃ (g : ℝ) (h : S → ℝ),
      ∀ s, g + h s = policyReward M (π θ₀) s + ∑ y, policyKernel M (π θ₀) s y * h y) ∧
    ∀ (g : ℝ) (h : S → ℝ),
      (∀ s, g + h s = policyReward M (π θ₀) s + ∑ y, policyKernel M (π θ₀) s y * h y) →
      HasFDerivAt (fun θ => ∑ s, d θ s * policyReward M (π θ) s)
        (∑ s, d θ₀ s • ∑ a, (M.reward s a - g + ∑ y, M.prob s a y * h y) • D s a) θ₀ := by
  classical
  have hd₀ := hd.self_of_nhds
  -- the hypotheses in matrix form
  have hdv : ∀ᶠ θ in 𝓝 θ₀, (∀ s, 0 ≤ d θ s) ∧ ∑ s, d θ s = 1 ∧
      d θ ᵥ* policyKernel M (π θ) = d θ :=
    hd.mono fun θ hθ => ⟨hθ.1, hθ.2.1, funext hθ.2.2⟩
  have huniqv : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 →
      v ᵥ* policyKernel M (π θ₀) = v → v = d θ₀ := fun v hv0 hv1 hv =>
    huniq v hv0 hv1 fun y => congrFun hv y
  have hT := MathlibExt.Probability.tendsto_stationary_of_eventually
    (fun s y => tendsto_finsetSum _ fun a _ => (hD s a).continuousAt.mul continuousAt_const)
    hdv huniqv
  refine ⟨hT, ?_, fun g h heval => ?_⟩
  · -- the evaluation: `h - P h = r - g` with `g` the stationary average of `r`
    obtain ⟨h, hh⟩ := MathlibExt.Probability.exists_sub_mulVec_eq (policyKernel_mem hM (π θ₀))
      ⟨hd₀.2.1, funext hd₀.2.2⟩ huniqv
      (f := fun s => policyReward M (π θ₀) s - d θ₀ ⬝ᵥ policyReward M (π θ₀)) (by
        simp only [dotProduct, mul_sub, sum_sub_distrib, ← sum_mul, hd₀.2.1, one_mul, sub_self])
    refine ⟨d θ₀ ⬝ᵥ policyReward M (π θ₀), h, fun s => ?_⟩
    have := congrFun hh s
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at this ⊢
    linarith
  set q : S → A → ℝ := fun s a => M.reward s a - g + ∑ y, M.prob s a y * h y
  -- the change of the policy weighted by `q`, in each state, vanishes at `θ₀`
  set φ : S → E → ℝ := fun s θ => ∑ a, ((π θ).prob s a - (π θ₀).prob s a) * q s a
  have hφ : ∀ s, HasFDerivAt (φ s) (∑ a, q s a • D s a) θ₀ := fun s =>
    HasFDerivAt.fun_sum (u := univ) fun a _ => ((hD s a).sub_const _).mul_const (q s a)
  have hφ0 : ∀ s, φ s θ₀ = 0 := fun s => by simp [φ]
  have hsum := HasFDerivAt.fun_sum (u := univ) fun s _ =>
    hasFDerivAt_mul_of_eq_zero (((continuous_apply s).tendsto _).comp hT) (hφ s) (hφ0 s)
  -- near `θ₀` the average reward is `g` plus the stationary average of `φ`
  obtain ⟨hdiff, hg⟩ := average_reward_difference heval
  have hgθ₀ := hg (d θ₀) hd₀.2.1 hd₀.2.2
  refine (hsum.const_add g).congr_of_eventuallyEq (hd.mono fun θ hθ => ?_)
  have := hdiff (π θ) (d θ) hθ.2.1 hθ.2.2
  simp only [φ, q, Function.comp_apply]
  linarith

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
