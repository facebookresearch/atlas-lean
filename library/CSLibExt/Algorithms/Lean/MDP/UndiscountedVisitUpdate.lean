/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.NaturalPolicyGradient
public import MathlibExt.Analysis.Calculus.DotProductGradient
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The policy-gradient update without discount weights need not be a gradient

The policy gradient theorem weighs time `t` by `γ^t`: the gradient of the value `J(θ) = V^{π_θ}(s₀)`
is `∑_t γ^t ∑_s P^t(s₀, s) ∑_a ∇π_θ(a | s) Q^{π_θ}(s, a)`, where `P^t(s₀, s)` is the probability of
being in state `s` at time `t`. A common simplification drops the factor `γ^t` but keeps the
discounted action values. This file shows, on a process with two decisions, that, for every discount
$0 \le \gamma < 1$, the resulting update is not the gradient of any function, even locally. This
example, its closed forms and its conclusion for every $0 \le \gamma < 1$ are Theorem 4.4 of Nota
and Thomas (see the references).

The process (`twoDecisionMDP`) is a finite discounted process of `MDP` with three states: in state
`0`, action `0` leads to state `1` with reward `0` and action `1` ends the episode with reward `0`;
in state `1`, action `0` earns `1`, action `1` earns `0`, and both end the episode; the end is an
absorbing state `2` with reward `0`. The policies are logistic (`logisticPolicy`, a soft-max policy
`StochasticPolicy.softmax`): `θ ∈ ℝ²` gives action `0` the probability `σ(θ₀)` in state `0` and
`σ(θ₁)` in state `1`, with `σ(x) = 1 / (1 + e^{-x})`, and the absorbing state has fixed
probabilities. `weightedUpdate hγ0 hγ1 w θ` is the update with weight `w^t` on time `t`, built
from the visit probabilities `(policyKernel M π_θ ^ t) 0 s`, the partial derivatives of the policy
(Mathlib's `deriv` along a coordinate) and the action values `stochQValue`.

* `undiscountedVisitUpdate_not_gradient`: for every `0 ≤ γ < 1`, the update with weight `γ^t` is
  the gradient of `J` at every `θ`; the update with weight `1` is the gradient of no function on
  any nonempty open set.

The proof computes everything in closed form: `J(θ) = γ σ(θ₀) σ(θ₁)`, and the update with weight
`w^t` is `(γ σ'(θ₀) σ(θ₁), w σ(θ₀) σ'(θ₁))`, with `σ' = σ (1 - σ)`; only the times `0` and `1`
contribute, since the absorbing state has fixed probabilities. If the update with `w = 1` were the
gradient of a function on a nonempty open set, the second derivative of that function would be
symmetric at every point of the set (Mathlib's `second_derivative_symmetric_of_eventually`), so the
two off-diagonal entries of the Jacobian of the update would agree: `γ σ'(θ₀) σ'(θ₁) = σ'(θ₀)
σ'(θ₁)`, hence `γ = 1`.

## References

* C. Nota and P. S. Thomas, *Is the Policy Gradient a Gradient?*, International Conference on
  Autonomous Agents and Multiagent Systems (AAMAS), 2020, arXiv:1906.07073v3, Theorem 4.4 and Figure
  1, p. 3 (not read; unverified).
* R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy gradient methods for reinforcement
  learning with function approximation*, Advances in Neural Information Processing Systems 12, 2000
  (Theorem 1) (not read; unverified).
-/

@[expose] public section

open Finset Real Filter
open scoped Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.UndiscountedVisitUpdate

/-! ### The process and the updates -/

/-- **A discounted process with two decisions.** The states are $0$, $1$ and $2$ and the actions $0$
and $1$. In state $0$, action $0$ leads to state $1$ and action $1$ to state $2$, both with reward
$0$; in state $1$, action $0$ earns $1$, action $1$ earns $0$, and both lead to state $2$; state $2$
is absorbing, with reward $0$ for both actions.

Source: the process of C. Nota and P. S. Thomas, *Is the Policy Gradient a Gradient?*, AAMAS 2020,
arXiv:1906.07073v3, Theorem 4.4 and Figure 1, p. 3 (not read; unverified), with the states $s_1,
s_2, s_3$ numbered $0, 1, 2$ and the action $a_1$ numbered $0$. -/
noncomputable def twoDecisionMDP : MDP (Fin 3) (Fin 2) ℝ where
  reward s a := if s = 1 ∧ a = 0 then 1 else 0
  prob s a s' := if s = 0 ∧ a = 0 then (if s' = 1 then 1 else 0) else (if s' = 2 then 1 else 0)

/-- **The transitions of the process with two decisions are probabilities.** Its transition weights
are nonnegative and sum to $1$ over the next state, for every state and action.

Source: derived here. -/
theorem twoDecisionMDP_stochastic : twoDecisionMDP.Stochastic := by
  refine ⟨fun s a s' ↦ ?_, fun s a ↦ ?_⟩
  · simp only [twoDecisionMDP]
    split_ifs <;> norm_num
  · simp only [twoDecisionMDP, Fin.sum_univ_three]
    split_ifs <;> simp_all

/-- **Logistic policies of the process with two decisions.** For $\theta = (\theta_0, \theta_1) \in
\mathbb{R}^2$, the softmax policy whose logit of action $0$ is $\theta_0$ in state $0$ and
$\theta_1$ in state $1$, all the other logits being $0$: it plays action $0$ with probability
$\sigma(\theta_0)$ in state $0$ and $\sigma(\theta_1)$ in state $1$, where $\sigma(x) = 1/(1 +
e^{-x})$, and each action with probability $1/2$ in state $2$.

Source: the policies of C. Nota and P. S. Thomas, *Is the Policy Gradient a Gradient?*, AAMAS 2020,
arXiv:1906.07073v3, Theorem 4.4 and Figure 1, p. 3 (not read; unverified), which play $a_1$ in $s_i$
with probability $\sigma(\theta_i)$ and are uniform in the terminal state. -/
noncomputable def logisticPolicy (θ : Fin 2 → ℝ) : StochasticPolicy (Fin 3) (Fin 2) :=
  StochasticPolicy.softmax fun s a ↦
    if a = 0 ∧ s = 0 then θ 0 else if a = 0 ∧ s = 1 then θ 1 else 0

/-- **Policy-gradient update with weights $w^t$ for the process with two decisions.** Let $0 \le
\gamma < 1$, $w$ real and $\theta \in \mathbb{R}^2$; let $\pi_\theta$ be the logistic policy,
$P_\theta^t(s)$ the probability of being in state $s$ at time $t$ from state $0$ under $\pi_\theta$,
and $Q^{\pi_\theta}$ its discounted action values. The coordinate $i \in \{0, 1\}$ of the update is
$$\sum_{t \ge 0} w^t \sum_s P_\theta^t(s) \sum_u \frac{\partial \pi_\theta(u \mid s)}{\partial
\theta_i}\, Q^{\pi_\theta}(s, u),$$ where the sum of a series that does not converge is read as $0$.

Source: introduced here with an arbitrary real weight $w$. The case $w = \gamma$ is the expression
of the policy gradient theorem: Sutton, McAllester, Singh and Mansour, *Policy Gradient Methods for
Reinforcement Learning with Function Approximation*, NeurIPS 1999, Theorem 1 (discounted start-state
form) (not read; unverified). The case $w = 1$ is the update of C. Nota and P. S. Thomas, *Is the
Policy Gradient a Gradient?*, AAMAS 2020, arXiv:1906.07073v3, Theorem 4.4 and Figure 1, p. 3 (not
read; unverified). -/
noncomputable def weightedUpdate {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (w : ℝ)
    (θ : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  ∑' t : ℕ, w ^ t * ∑ s, (policyKernel twoDecisionMDP (logisticPolicy θ) ^ t) 0 s *
    ∑ a, deriv (fun x ↦ (logisticPolicy (Function.update θ i x)).prob s a) (θ i) *
      stochQValue twoDecisionMDP_stochastic hγ0 hγ1 (logisticPolicy θ) s a

/-! ### Closed forms -/

-- `e^x / (e^x + 1) = σ(x)`.
private theorem exp_div_eq_sigmoid (x : ℝ) : exp x / (exp x + 1) = sigmoid x := by
  rw [sigmoid_def, exp_neg]
  have := exp_pos x
  field_simp

-- `1 / (e^x + 1) = 1 - σ(x)`.
private theorem inv_exp_add_one (x : ℝ) : (exp x + 1)⁻¹ = 1 - sigmoid x := by
  rw [← exp_div_eq_sigmoid]
  have := exp_pos x
  field_simp
  ring

-- The probabilities of the logistic policies.
private theorem logisticPolicy_prob (θ : Fin 2 → ℝ) (s : Fin 3) (a : Fin 2) :
    (logisticPolicy θ).prob s a =
      ![![sigmoid (θ 0), 1 - sigmoid (θ 0)], ![sigmoid (θ 1), 1 - sigmoid (θ 1)], ![1 / 2, 1 / 2]]
        s a := by
  rw [logisticPolicy, StochasticPolicy.softmax_prob]
  fin_cases s <;> fin_cases a <;>
    simp [Fin.sum_univ_two, exp_div_eq_sigmoid, inv_exp_add_one]

variable {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hγ0 hγ1 in
/-- **Values of the logistic policies in the process with two decisions.** For $0 \le \gamma < 1$
and $\theta \in \mathbb{R}^2$, the discounted value of the logistic policy $\pi_\theta$ is $\gamma
\sigma(\theta_0) \sigma(\theta_1)$ in state $0$, $\sigma(\theta_1)$ in state $1$ and $0$ in state
$2$, where $\sigma(x) = 1/(1 + e^{-x})$.

Source: derived here. -/
theorem stochValue_logistic (θ : Fin 2 → ℝ) :
    stochValue twoDecisionMDP γ twoDecisionMDP_stochastic hγ0 hγ1 (logisticPolicy θ) =
      ![γ * (sigmoid (θ 0) * sigmoid (θ 1)), sigmoid (θ 1), 0] := by
  refine (eq_stochValue twoDecisionMDP_stochastic hγ0 hγ1 _ fun s ↦ ?_).symm
  simp only [logisticPolicy_prob, qValue, twoDecisionMDP, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases s <;> simp; ring

include hγ0 hγ1 in
-- The action values.
private theorem stochQValue_logistic (θ : Fin 2 → ℝ) (s : Fin 3) (a : Fin 2) :
    stochQValue twoDecisionMDP_stochastic hγ0 hγ1 (logisticPolicy θ) s a =
      ![![γ * sigmoid (θ 1), 0], ![1, 0], ![0, 0]] s a := by
  rw [stochQValue, stochValue_logistic]
  simp only [qValue, twoDecisionMDP, Fin.sum_univ_three]
  fin_cases s <;> fin_cases a <;> simp

-- The transition matrix of the states under a logistic policy.
private theorem policyKernel_logistic (θ : Fin 2 → ℝ) (s s' : Fin 3) :
    policyKernel twoDecisionMDP (logisticPolicy θ) s s' =
      ![![0, sigmoid (θ 0), 1 - sigmoid (θ 0)], ![0, 0, 1], ![0, 0, 1]] s s' := by
  simp only [policyKernel, logisticPolicy_prob, twoDecisionMDP, Fin.sum_univ_two]
  fin_cases s <;> fin_cases s' <;> simp; norm_num

-- From time `2` on, the episode has ended: the visit probabilities are those of state `2`.
private theorem policyKernel_pow_add_two (θ : Fin 2 → ℝ) :
    ∀ t : ℕ, ∀ s, (policyKernel twoDecisionMDP (logisticPolicy θ) ^ (t + 2)) 0 s =
      if s = 2 then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro s
    rw [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [policyKernel_logistic]
    fin_cases s <;> simp
  | succ t ih =>
    intro s
    rw [show t + 1 + 2 = (t + 2) + 1 by ring, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [ih, policyKernel_logistic]
    fin_cases s <;> simp

-- The partial derivatives of the policy along the coordinates of `θ`.
private theorem deriv_logistic_prob (θ : Fin 2 → ℝ) (i : Fin 2) (s : Fin 3) (a : Fin 2) :
    deriv (fun x ↦ (logisticPolicy (Function.update θ i x)).prob s a) (θ i) =
      ![![![sigmoid (θ 0) * (1 - sigmoid (θ 0)), -(sigmoid (θ 0) * (1 - sigmoid (θ 0)))],
          ![0, 0]],
        ![![0, 0],
          ![sigmoid (θ 1) * (1 - sigmoid (θ 1)), -(sigmoid (θ 1) * (1 - sigmoid (θ 1)))]],
        ![![0, 0], ![0, 0]]] s i a := by
  simp only [logisticPolicy_prob]
  fin_cases s <;> fin_cases i <;> fin_cases a <;>
    simp [deriv_sigmoid, deriv_const_sub]

include hγ0 hγ1 in
/-- **Closed form of the policy-gradient update with weights $w^t$ in the process with two
decisions.** For $0 \le \gamma < 1$, real $w$ and $\theta \in \mathbb{R}^2$, the update is
$\bigl(\gamma \sigma'(\theta_0) \sigma(\theta_1),\ w \sigma(\theta_0) \sigma'(\theta_1)\bigr)$,
where $\sigma(x) = 1/(1 + e^{-x})$ and $\sigma' = \sigma (1 - \sigma)$.

Source: for $w = 1$, these closed forms $\gamma\sigma'(\theta_0)\sigma(\theta_1)$ and
$\sigma(\theta_0)\sigma'(\theta_1)$ are those of C. Nota and P. S. Thomas, *Is the Policy Gradient a
Gradient?*, AAMAS 2020, arXiv:1906.07073v3, Theorem 4.4 and Figure 1, p. 3 (not read; unverified).
Derived here: the formula for an arbitrary real $w$, with its proof. -/
theorem weightedUpdate_eq (w : ℝ) (θ : Fin 2 → ℝ) :
    weightedUpdate hγ0 hγ1 w θ =
      ![γ * (sigmoid (θ 0) * (1 - sigmoid (θ 0))) * sigmoid (θ 1),
        w * (sigmoid (θ 0) * (sigmoid (θ 1) * (1 - sigmoid (θ 1))))] := by
  funext i
  rw [weightedUpdate, tsum_eq_sum (s := range 2) fun t ht ↦ ?_]
  · simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
      Matrix.one_apply, Fin.sum_univ_three, deriv_logistic_prob, stochQValue_logistic,
      policyKernel_logistic]
    fin_cases i <;> simp; ring
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 2 := ⟨t - 2, by simp at ht; omega⟩
    simp only [policyKernel_pow_add_two, Fin.sum_univ_three, deriv_logistic_prob]
    fin_cases i <;> simp

/-! ### The theorem -/

-- The derivative of `θ ↦ σ(θ j)`.
private theorem hasFDerivAt_sigmoid_apply (θ : Fin 2 → ℝ) (j : Fin 2) :
    HasFDerivAt (fun θ : Fin 2 → ℝ ↦ sigmoid (θ j))
      ((sigmoid (θ j) * (1 - sigmoid (θ j))) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j)) θ := by
  have h := HasDerivAt.comp_hasFDerivAt (f := fun θ : Fin 2 → ℝ ↦ θ j) (h₂ := sigmoid) θ
    (hasDerivAt_sigmoid (θ j)) (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) j θ)
  exact h

-- The map `x ↦ dotL x`, as a continuous linear map.
private noncomputable def dotLCLM : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

-- `dotLCLM x` is the functional `v ↦ v ⬝ᵥ x`.
private theorem dotLCLM_apply (x : Fin 2 → ℝ) : dotLCLM x = dotL x := by
  ext v
  simp [dotLCLM, dotL_apply, dotProduct, Fin.sum_univ_two, mul_comm]

/-- **With discount $0 \le \gamma < 1$ and without the weights $\gamma^t$, the policy-gradient
update of a process with two decisions and logistic policies is the gradient of no function on any
nonempty open set.** Consider the following discounted decision process, with discount $0 \le \gamma
< 1$: the episode ends after at most two decisions. In the first state, action $a$ leads to the
second state and action $b$ ends the episode, both with reward $0$; in the second state, action $c$
earns $1$, action $d$ earns $0$, and the episode ends. For $\theta = (\theta_0, \theta_1) \in
\mathbb{R}^2$ the policy $\pi_\theta$ plays $a$ with probability $\sigma(\theta_0)$ and $c$ with
probability $\sigma(\theta_1)$, where $\sigma(x) = 1/(1 + e^{-x})$. Let $J(\theta)$ be the expected
discounted reward of $\pi_\theta$ from the first state, $Q^{\pi_\theta}(s, u)$ its action values,
$P_\theta^t(s)$ the probability of being in state $s$ at time $t$ from the first state, and for $w
\in \mathbb{R}$ let $g_w(\theta) \in \mathbb{R}^2$ have the coordinates, for $i = 0, 1$,
$$g_w(\theta)_i = \sum_{t \ge 0} w^t \sum_s P_\theta^t(s) \sum_u \frac{\partial \pi_\theta(u \mid
s)}{\partial \theta_i} \, Q^{\pi_\theta}(s, u).$$ The policy gradient theorem uses $w = \gamma$; a
common simplification drops the factor $\gamma^t$, that is, takes $w = 1$.

1. For every $\theta$, $J$ is differentiable at $\theta$ with gradient $g_\gamma(\theta)$.
2. There is no function $f$ on $\mathbb{R}^2$ whose gradient is $g_1(\theta)$ at every $\theta$
   of a nonempty open set.

Source: item 1 is the policy gradient theorem for the process with two decisions: Sutton,
McAllester, Singh and Mansour, *Policy Gradient Methods for Reinforcement Learning with Function
Approximation*, NeurIPS 1999, Theorem 1 (discounted start-state form) (not read; unverified). Item 2
is C. Nota and P. S. Thomas, *Is the Policy Gradient a Gradient?*, AAMAS 2020, arXiv:1906.07073v3,
Theorem 4.4 and Figure 1, p. 3 (not read; unverified), for the same process, the same logistic
policies and every $0 \le \gamma < 1$. -/
theorem undiscountedVisitUpdate_not_gradient :
    (∀ θ, HasFDerivAt (fun θ ↦ stochValue twoDecisionMDP γ twoDecisionMDP_stochastic hγ0 hγ1
        (logisticPolicy θ) 0) (dotL (weightedUpdate hγ0 hγ1 γ θ)) θ) ∧
    ∀ U : Set (Fin 2 → ℝ), IsOpen U → U.Nonempty →
      ¬ ∃ f : (Fin 2 → ℝ) → ℝ, ∀ θ ∈ U, HasFDerivAt f (dotL (weightedUpdate hγ0 hγ1 1 θ)) θ := by
  refine ⟨fun θ ↦ ?_, fun U hU ⟨x, hx⟩ ⟨f, hf⟩ ↦ ?_⟩
  · -- The value `γ σ(θ₀) σ(θ₁)` has gradient `(γ σ'(θ₀) σ(θ₁), γ σ(θ₀) σ'(θ₁))`.
    have hJ : (fun θ ↦ stochValue twoDecisionMDP γ twoDecisionMDP_stochastic hγ0 hγ1
        (logisticPolicy θ) 0) = fun θ : Fin 2 → ℝ ↦ γ * (sigmoid (θ 0) * sigmoid (θ 1)) := by
      funext θ
      rw [stochValue_logistic]
      rfl
    rw [hJ, weightedUpdate_eq]
    have h := ((hasFDerivAt_sigmoid_apply θ 0).mul (hasFDerivAt_sigmoid_apply θ 1)).const_mul γ
    refine h.congr_fderiv ?_
    ext v
    simp [dotL_apply, dotProduct, Fin.sum_univ_two]
    ring
  · -- Near `x` the update is `G y = (γ σ'(y₀) σ(y₁), σ(y₀) σ'(y₁))`.
    set G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦
      ![γ * (sigmoid (y 0) * (1 - sigmoid (y 0))) * sigmoid (y 1),
        1 * (sigmoid (y 0) * (sigmoid (y 1) * (1 - sigmoid (y 1))))] with hG
    have hf' : ∀ᶠ y in 𝓝 x, HasFDerivAt f (dotL (G y)) y :=
      eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
        have := hf y hy
        rwa [weightedUpdate_eq] at this
    have hGd : Differentiable ℝ G := by
      rw [differentiable_pi]
      intro i
      fin_cases i
      · exact (by fun_prop : Differentiable ℝ fun y : Fin 2 → ℝ ↦
          γ * (sigmoid (y 0) * (1 - sigmoid (y 0))) * sigmoid (y 1))
      · exact (by fun_prop : Differentiable ℝ fun y : Fin 2 → ℝ ↦
          1 * (sigmoid (y 0) * (sigmoid (y 1) * (1 - sigmoid (y 1)))))
    set G' := fderiv ℝ G x
    have hGx : HasFDerivAt G G' x := (hGd x).hasFDerivAt
    have hx2 : HasFDerivAt (fun y ↦ dotL (G y)) (dotLCLM.comp G') x := by
      have := dotLCLM.hasFDerivAt.comp x hGx
      simp only [Function.comp_def, dotLCLM_apply] at this
      exact this
    -- The symmetry of the second derivative.
    have hsym := second_derivative_symmetric_of_eventually hf' hx2 (Pi.single 0 1) (Pi.single 1 1)
    simp only [ContinuousLinearMap.comp_apply, dotLCLM_apply, dotL_apply, dotProduct,
      Fin.sum_univ_two, Pi.single_apply] at hsym
    simp only [zero_ne_one, one_ne_zero, ite_false, ite_true, zero_mul, one_mul, zero_add,
      add_zero] at hsym
    -- The two mixed partial derivatives of `G` at `x`.
    have hline : ∀ e : Fin 2 → ℝ, ∀ i : Fin 2,
        HasDerivAt (fun s : ℝ ↦ G (x + s • e) i) (G' e i) 0 := by
      intro e i
      have hl : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hGx' : HasFDerivAt G G' (x + (0 : ℝ) • e) := by simpa using hGx
      have h := hGx'.comp_hasDerivAt (0 : ℝ) hl
      exact hasDerivAt_pi.1 h i
    set d0 := sigmoid (x 0) * (1 - sigmoid (x 0))
    set d1 := sigmoid (x 1) * (1 - sigmoid (x 1))
    have h01 : G' (Pi.single 0 1) 1 = d0 * d1 := by
      have h := (((hasDerivAt_sigmoid (x 0 + 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (x 0))).mul_const d1).const_mul (1 : ℝ)
      refine (hline (Pi.single 0 1) 1).unique (h.congr_of_eventuallyEq ?_ |>.congr_deriv ?_)
      · exact Filter.Eventually.of_forall fun s ↦ by simp [hG, d1]
      · simp [d0]
    have h10 : G' (Pi.single 1 1) 0 = γ * d0 * d1 := by
      have h := (((hasDerivAt_sigmoid (x 1 + 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_add (x 1))).const_mul (γ * d0))
      refine (hline (Pi.single 1 1) 0).unique (h.congr_of_eventuallyEq ?_ |>.congr_deriv ?_)
      · exact Filter.Eventually.of_forall fun s ↦ by simp [hG, d0]
      · simp [d1]
    rw [h01, h10] at hsym
    have hd0 : 0 < d0 := mul_pos (sigmoid_pos _) (by linarith [sigmoid_lt_one (x 0)])
    have hd1 : 0 < d1 := mul_pos (sigmoid_pos _) (by linarith [sigmoid_lt_one (x 1)])
    have : (1 - γ) * (d0 * d1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (mul_pos hd0 hd1).ne'

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.UndiscountedVisitUpdate
