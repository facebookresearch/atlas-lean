/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure
public import CSLibExt.Algorithms.Lean.MDP.LinearMixtureMDP

/-!
# Bellman closure of linear action values at one stage of an episodic process

Let `M : CountableEpisodicMDP S A H` be an episodic Markov decision process on finitely many
states `S` and finitely many actions `A`, with horizon `H`: stage `h : Fin H` has the reward
`M.reward h : S → A → ℝ`, with values in `[0, 1]`, and the transition kernel
`M.trans h : S → A → PMF S`. Fix a stage `h` and a feature map `φ : S → A → Fin d → ℝ`.

* `CountableEpisodicMDP.bellman_closure_forces_linear_transitions`: if every state has two
  actions with different features and, for every policy `π : S → A`, the Bellman operator
  `qPolicyBellman (M.reward h) (M.trans h) π` of stage `h` maps the linear action values
  `linearQClass φ` into themselves, then the kernel of stage `h` is linear in the features:
  `(M.trans h x a x').toReal = φ x a ⬝ᵥ μ x'` for some `μ : S → Fin d → ℝ`.

It is `exists_linear_transition_of_bellman_closed` of
`CSLibExt.Algorithms.Lean.MDP.LinearBellmanClosure` applied to the reward and the kernel of stage
`h`, which form one step of a Markov decision process.

## References

C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear
Function Approximation*, arXiv:1907.05388v2, Section 5, Eq. (8) and Proposition 5.1, proved in
Appendix A (not read; unverified).
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace CountableEpisodicMDP

/-- **Bellman closure of linear Q-functions forces linear transitions.** Let $\mathcal{S}$ be a
finite set of states carrying a σ-algebra in which singletons are measurable, $\mathcal{A}$ a
finite set of actions and $H, d \in \mathbb{N}$. Fix an episodic Markov decision process with
horizon $H$ on $\mathcal{S}$ and $\mathcal{A}$, a stage $h \in \{0, \dots, H - 1\}$ of it (there
is none when $H = 0$), with its deterministic reward
$r_h : \mathcal{S} \times \mathcal{A} \to [0, 1]$ and its transition kernel $\mathbb{P}_h$, which
assigns to each pair $(x, a)$ a probability mass function $\mathbb{P}_h(\cdot \mid x, a)$ on
$\mathcal{S}$, and a feature map
$\phi : \mathcal{S} \times \mathcal{A} \to \mathbb{R}^d$. Let
$\mathcal{Q} = \{(x, a) \mapsto \phi(x, a)^{\mathsf T} w : w \in \mathbb{R}^d\}$. For a policy
$\pi : \mathcal{S} \to \mathcal{A}$ and $Q : \mathcal{S} \times \mathcal{A} \to \mathbb{R}$ let

$$
(\mathbb{T}^\pi_h Q)(x, a) = r_h(x, a)
  + \mathbb{E}_{x' \sim \mathbb{P}_h(\cdot \mid x, a)}\big[Q(x', \pi(x'))\big],
$$

where the expectation of a real function under a probability mass function is its integral
against the associated probability measure; on the finite set $\mathcal{S}$ it is
$\sum_{x' \in \mathcal{S}} \mathbb{P}_h(x' \mid x, a) \, Q(x', \pi(x'))$. Assume that for every
$x \in \mathcal{S}$ there are actions $a, \bar a$ with $\phi(x, a) \ne \phi(x, \bar a)$. If
$\mathbb{T}^\pi_h \mathcal{Q} \subseteq \mathcal{Q}$ for every policy $\pi$, then there are vectors
$\mu_h(x') \in \mathbb{R}^d$, $x' \in \mathcal{S}$, with

$$
\mathbb{P}_h(x' \mid x, a) = \langle \phi(x, a), \mu_h(x') \rangle
  \quad \text{for all } x, x' \in \mathcal{S},\ a \in \mathcal{A},
$$

each mass read as a real number: the transition kernel at stage $h$ factors through the features
as in a linear MDP. The conclusion is this factorization only; it makes no claim about the
normalization of $\mu_h$ or about the reward.

Two remarks, which this statement does not formalize: linear realizability of a single value
function does not give this factorization; and the hypothesis, which quantifies over all
policies, is a completeness condition on the whole linear class, much stronger than linear
realizability of the optimal action-value function $Q^\star$ alone. They are not credited to the
source below. For a process whose stages all have the same reward and the same kernel, parts 2
and 3 of `Cslib.Algorithms.Lean.MarkovDecision.bellman_closure_forces_linear_transitions` prove
both comparisons.

Source: C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with
Linear Function Approximation*, arXiv:1907.05388v2, Proposition 5.1 with Eq. (8), proved in
Appendix A (not read; unverified); Conference on Learning Theory (COLT 2020), PMLR 125
(not read; unverified); Mathematics of Operations Research 48(3) (2023), 1496–1521,
doi:10.1287/moor.2022.1309 (not read; unverified). -/
theorem bellman_closure_forces_linear_transitions {S A : Type*} [Finite S] [Finite A]
    [MeasurableSpace S] [MeasurableSingletonClass S] {H d : ℕ} (M : CountableEpisodicMDP S A H)
    (h : Fin H) (φ : S → A → Fin d → ℝ) (hφ : ∀ x, ∃ a b, φ x a ≠ φ x b)
    (hclosed : ∀ π : S → A,
      qPolicyBellman (M.reward h) (M.trans h) π '' linearQClass φ ⊆ linearQClass φ) :
    ∃ μ : S → Fin d → ℝ, ∀ x x' a, (M.trans h x a x').toReal = φ x a ⬝ᵥ μ x' :=
  exists_linear_transition_of_bellman_closed (M.reward h) (M.trans h) φ hφ hclosed

end CountableEpisodicMDP

end Cslib.Algorithms.Lean.MarkovDecision
