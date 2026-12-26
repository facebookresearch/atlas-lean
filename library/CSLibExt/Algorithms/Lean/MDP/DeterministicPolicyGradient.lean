/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The deterministic policy gradient theorem on finite state spaces

In a finite discounted decision process whose actions are vectors of a real normed space `F`, a
deterministic policy is a map `μ : S → F`. Its value `V^μ` (`detValue`) is the value of the Markov
reward process with the transition matrix `P(s, μ(s), ·)` (`detKernel`) and the reward
`r(s, μ(s))`, its action values are `Q^μ(s, a) = r(s, a) + γ ∑ y, P(s, a, y) V^μ(y)` (`qValue`),
and `d^μ` (`detOccupancy`) is its normalized discounted occupancy. For a start weight `ρ` the
objective is `∑ s, ρ s V^μ(s)` (`detObjective`). There is no sum over actions, so the policy
gradient theorem for stochastic policies with finitely many actions does not apply.

* `hasFDerivAt_detObjective`: for a family `μ_θ` differentiable at `θ₀`, with rewards and
  transition probabilities differentiable in the action at the actions of `μ_{θ₀}`, the objective
  is differentiable at `θ₀`, with derivative
  `(1 - γ)⁻¹ ∑ s, (∑ s₀, ρ s₀ d(s₀, s)) D_a Q(s, μ_{θ₀}(s)) ∘ D_θ μ_{θ₀}(s)`, where
  `D_a Q(s, ·) = D_a r(s, ·) + γ ∑ y, V(y) D_a P(s, ·, y)`.
* `detObjective_sub`: the performance difference of two deterministic policies, without any
  differentiability.

The proof follows the one of the stochastic policy gradient theorem. The difference of the
values of two policies is the value, along the new policy, of the advantages
`Q^μ(s, μ'(s)) - V^μ(s)` of its actions; this gives the performance difference through the
occupancy. For the derivative, the occupancy of `μ_θ` is continuous at `θ₀`, the advantage of
`μ_θ(s)` over `μ_{θ₀}` vanishes at `θ₀` and has the chain-rule derivative, and a continuous factor
times a function vanishing at the base point can be held fixed.

## References

* D. Silver, G. Lever, N. Heess, T. Degris, D. Wierstra and M. Riedmiller, *Deterministic Policy
  Gradient Algorithms*, International Conference on Machine Learning (ICML), 2014 (not read;
  unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Asymptotics Filter Topology Matrix

variable {S F Θ : Type*} [Fintype S] [DecidableEq S] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {M : MDP S F ℝ} {γ : ℝ}

/-! ### Deterministic policies with vector actions -/

-- The transition matrix of the deterministic policy `μ : S → F`.
@[nolint docBlame]
def detKernel (M : MDP S F ℝ) (μ : S → F) : Matrix S S ℝ := fun s y ↦ M.prob s (μ s) y

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
-- The transition matrix of a deterministic policy is row stochastic.
theorem detKernel_mem (hM : M.Stochastic) (μ : S → F) : detKernel M μ ∈ rowStochastic ℝ S :=
  mem_rowStochastic_iff_sum.2 ⟨fun s y ↦ hM.1 s (μ s) y, fun s ↦ hM.2 s (μ s)⟩

-- The value `V^μ`: the value of the Markov reward process of `μ`.
@[nolint docBlame]
noncomputable def detValue (M : MDP S F ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (μ : S → F) : S → ℝ :=
  mrpValue (detKernel M μ) (detKernel_mem hM μ) hγ0 hγ1 (fun s ↦ M.reward s (μ s))

-- The normalized discounted occupancy of `μ` from `s₀`.
@[nolint docBlame]
noncomputable def detOccupancy (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (μ : S → F)
    (s₀ s : S) : ℝ :=
  visitation (detKernel_mem hM μ) hγ0 hγ1 s₀ s

-- The objective `∑ s, ρ s V^μ(s)`.
@[nolint docBlame]
noncomputable def detObjective (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : S → ℝ)
    (μ : S → F) : ℝ :=
  ∑ s, ρ s * detValue M γ hM hγ0 hγ1 μ s

/-! ### Performance difference -/

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
-- The values satisfy the Bellman equation: `V^μ(s) = Q^μ(s, μ(s))`.
private theorem qValue_detValue_self (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (μ : S → F) (s : S) :
    qValue M γ (detValue M γ hM hγ0 hγ1 μ) s (μ s) = detValue M γ hM hγ0 hγ1 μ s := by
  rw [detValue, mrpValue_eq (detKernel_mem hM μ) hγ0 hγ1]
  rfl

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- **The performance difference of two deterministic policies.** Let $S$ be a finite set of
states, $F$ a set of actions, $r(s, a)$ the rewards and $P(s, a, y)$ the transition probabilities
of a decision process ($P(s, a, \cdot)$ a probability vector for every $s$ and $a$), and
$0 \le \gamma < 1$ the discount. For a deterministic policy $\mu : S \to F$ let $V^\mu$ be the
solution of $V(s) = r(s, \mu(s)) + \gamma \sum_y P(s, \mu(s), y) V(y)$, let
$Q^\mu(s, a) = r(s, a) + \gamma \sum_y P(s, a, y) V^\mu(y)$, and let
$d^\mu(s_0, s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr_\mu(s_t = s \mid s_0)$ be the normalized
discounted occupancy. For real start weights $\rho$ and two policies $\mu$ and $\mu'$,
$$\sum_s \rho(s) \bigl(V^{\mu'}(s) - V^\mu(s)\bigr) = \frac{1}{1 - \gamma} \sum_s
\Bigl(\sum_{s_0} \rho(s_0) d^{\mu'}(s_0, s)\Bigr) \bigl(Q^\mu(s, \mu'(s)) - V^\mu(s)\bigr).$$

Source: derived here. Background: D. Silver, G. Lever, N. Heess, T. Degris, D. Wierstra and M.
Riedmiller, *Deterministic Policy Gradient Algorithms*, International Conference on Machine
Learning (ICML), 2014 (not read; unverified). -/
theorem detObjective_sub (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : S → ℝ)
    (μ μ' : S → F) :
    detObjective hM hγ0 hγ1 ρ μ' - detObjective hM hγ0 hγ1 ρ μ =
      (1 - γ)⁻¹ * ∑ s, (∑ s₀, ρ s₀ * detOccupancy hM hγ0 hγ1 μ' s₀ s) *
        (qValue M γ (detValue M γ hM hγ0 hγ1 μ) s (μ' s) - detValue M γ hM hγ0 hγ1 μ s) := by
  set V := detValue M γ hM hγ0 hγ1 μ
  set V' := detValue M γ hM hγ0 hγ1 μ'
  set adv : S → ℝ := fun s ↦ qValue M γ V s (μ' s) - V s
  have hK' := detKernel_mem hM μ'
  -- `V' - V` is the value of the advantages along `μ'`.
  have hdiff : V' - V = mrpValue (detKernel M μ') hK' hγ0 hγ1 adv := by
    refine eq_mrpValue hK' hγ0 hγ1 fun s ↦ ?_
    have e' : V' s = M.reward s (μ' s) + γ * ∑ y, M.prob s (μ' s) y * V' y :=
      mrpValue_eq hK' hγ0 hγ1 (fun s ↦ M.reward s (μ' s)) s
    simp only [Pi.sub_apply, adv, qValue, detKernel, mul_sub, Finset.sum_sub_distrib]
    linear_combination e'
  have h1 : ∀ s₀, ρ s₀ * (V' s₀ - V s₀) =
      (1 - γ)⁻¹ * ∑ s, ρ s₀ * detOccupancy hM hγ0 hγ1 μ' s₀ s * adv s := by
    intro s₀
    have h := sum_visitation_mul hK' hγ0 hγ1 adv s₀
    have hv : V' s₀ - V s₀ = mrpValue (detKernel M μ') hK' hγ0 hγ1 adv s₀ := by
      rw [← hdiff]; rfl
    have hs : ∑ s, ρ s₀ * detOccupancy hM hγ0 hγ1 μ' s₀ s * adv s =
        ρ s₀ * ∑ s, visitation hK' hγ0 hγ1 s₀ s * adv s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [detOccupancy]
      ring
    have hγ : 1 - γ ≠ 0 := by linarith
    rw [hv, hs, h]
    field_simp
  calc detObjective hM hγ0 hγ1 ρ μ' - detObjective hM hγ0 hγ1 ρ μ
      = ∑ s₀, ρ s₀ * (V' s₀ - V s₀) := by
        simp only [detObjective, ← Finset.sum_sub_distrib, mul_sub]
        rfl
    _ = ∑ s₀, (1 - γ)⁻¹ * ∑ s, ρ s₀ * detOccupancy hM hγ0 hγ1 μ' s₀ s * adv s :=
        Finset.sum_congr rfl fun s₀ _ ↦ h1 s₀
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]

/-! ### The gradient -/

omit [Fintype S] [DecidableEq S] [NormedAddCommGroup F] [NormedSpace ℝ F] in
-- A continuous factor times a function that vanishes at the base point: the factor can be held
-- fixed (the same argument as a private lemma of the stochastic policy gradient module).
private theorem hasFDerivAt_mul_of_eq_zero {g h : Θ → ℝ} {h' : Θ →L[ℝ] ℝ} {x : Θ}
    (hg : ContinuousAt g x) (hh : HasFDerivAt h h' x) (hh0 : h x = 0) :
    HasFDerivAt (fun y ↦ g y * h y) (g x • h') x := by
  have hg0 : (fun y ↦ g y - g x) =o[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by
      simpa only [sub_self] using hg.tendsto.sub (tendsto_const_nhds (x := g x)))
  have hhO : h =O[𝓝 x] (fun y ↦ ‖y - x‖) := by
    simpa only [hh0, sub_zero] using hh.isBigO_sub.norm_right
  have he : (fun y ↦ (g y - g x) * h y) =o[𝓝 x] (fun y ↦ y - x) :=
    (by simpa only [one_mul] using hg0.mul_isBigO hhO :
      (fun y ↦ (g y - g x) * h y) =o[𝓝 x] (fun y ↦ ‖y - x‖)).of_norm_right
  rw [hasFDerivAt_iff_isLittleO]
  refine (he.add (hh.const_mul (g x)).isLittleO).congr_left fun y ↦ ?_
  simp only [hh0, mul_zero]
  ring

/-- **The deterministic policy gradient theorem.** Let $S$ be a finite set of states, $F$ a real
normed space of actions, $r(s, a)$ the rewards and $P(s, a, y)$ the transition probabilities of a
decision process ($P(s, a, \cdot)$ a probability vector for every $s$ and $a$), and
$0 \le \gamma < 1$ the discount. For a deterministic policy $\mu : S \to F$ let $V^\mu$ be the
solution of $V(s) = r(s, \mu(s)) + \gamma \sum_y P(s, \mu(s), y) V(y)$, let
$Q^\mu(s, a) = r(s, a) + \gamma \sum_y P(s, a, y) V^\mu(y)$, and let
$d^\mu(s_0, s) = (1 - \gamma) \sum_{t \ge 0} \gamma^t \Pr_\mu(s_t = s \mid s_0)$ be the normalized
discounted occupancy. Let $\rho$ be real start weights, $J(\theta) = \sum_s \rho(s)
V^{\mu_\theta}(s)$ for a family of policies $\mu_\theta$ indexed by a real normed space, and
$\theta_0$ a parameter. Assume that every $\theta \mapsto \mu_\theta(s)$ has the derivative
$D\mu(s)$ at $\theta_0$, and that $a \mapsto r(s, a)$ and $a \mapsto P(s, a, y)$ have the
derivatives $Dr(s)$ and $DP(s, y)$ at $a = \mu_{\theta_0}(s)$. Write $\mu_0 = \mu_{\theta_0}$.

1. For every state $s$, $a \mapsto Q^{\mu_0}(s, a)$ has the derivative
   $D_aQ(s) = Dr(s) + \gamma \sum_y V^{\mu_0}(y) DP(s, y)$ at $a = \mu_0(s)$.
2. $J$ is differentiable at $\theta_0$ with the derivative
   $$\frac{1}{1 - \gamma} \sum_s \Bigl(\sum_{s_0} \rho(s_0) d^{\mu_0}(s_0, s)\Bigr)
   D_aQ(s) \circ D\mu(s).$$

Only the action values of $\mu_0$ are differentiated, in the action; the change of the values
inside them does not appear.

Source: derived here. Background: D. Silver, G. Lever, N. Heess, T. Degris, D. Wierstra and M.
Riedmiller, *Deterministic Policy Gradient Algorithms*, International Conference on Machine
Learning (ICML), 2014 (not read; unverified). -/
theorem hasFDerivAt_detObjective (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ρ : S → ℝ)
    {μ : Θ → S → F} {θ₀ : Θ} {Dμ : S → Θ →L[ℝ] F} {Dr : S → F →L[ℝ] ℝ}
    {DP : S → S → F →L[ℝ] ℝ} (hμ : ∀ s, HasFDerivAt (fun θ ↦ μ θ s) (Dμ s) θ₀)
    (hr : ∀ s, HasFDerivAt (M.reward s) (Dr s) (μ θ₀ s))
    (hP : ∀ s y, HasFDerivAt (fun a ↦ M.prob s a y) (DP s y) (μ θ₀ s)) :
    (∀ s, HasFDerivAt (qValue M γ (detValue M γ hM hγ0 hγ1 (μ θ₀)) s)
      (Dr s + γ • ∑ y, detValue M γ hM hγ0 hγ1 (μ θ₀) y • DP s y) (μ θ₀ s)) ∧
    HasFDerivAt (fun θ ↦ detObjective hM hγ0 hγ1 ρ (μ θ))
      ((1 - γ)⁻¹ • ∑ s, (∑ s₀, ρ s₀ * detOccupancy hM hγ0 hγ1 (μ θ₀) s₀ s) •
        (Dr s + γ • ∑ y, detValue M γ hM hγ0 hγ1 (μ θ₀) y • DP s y).comp (Dμ s)) θ₀ := by
  set V := detValue M γ hM hγ0 hγ1 (μ θ₀)
  -- The derivative of the action values in the action.
  have hQ : ∀ s, HasFDerivAt (qValue M γ V s)
      (Dr s + γ • ∑ y, V y • DP s y) (μ θ₀ s) := by
    intro s
    have h := (hr s).add ((HasFDerivAt.fun_sum (u := Finset.univ) fun y _ ↦
      (hP s y).mul_const (V y)).const_mul γ)
    exact h
  refine ⟨hQ, ?_⟩
  -- The occupancies are continuous in the parameter.
  set g : S → Θ → ℝ := fun s θ ↦ ∑ s₀, ρ s₀ * detOccupancy hM hγ0 hγ1 (μ θ) s₀ s
  have hK : ∀ s y, Tendsto (fun θ ↦ detKernel M (μ θ) s y) (𝓝 θ₀)
      (𝓝 (detKernel M (μ θ₀) s y)) := fun s y ↦
    (hP s y).continuousAt.tendsto.comp (hμ s).continuousAt.tendsto
  have hg : ∀ s, ContinuousAt (g s) θ₀ := by
    intro s
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun s₀ _ ↦ (Tendsto.const_mul (ρ s₀) ?_)
    simp only [detOccupancy, visitation]
    exact (tendsto_mrpValue_of_tendsto (fun θ ↦ detKernel_mem hM (μ θ))
      (detKernel_mem hM (μ θ₀)) hγ0 hγ1 hK (Pi.single s 1) s₀).const_mul (1 - γ)
  -- The advantages of the new actions vanish at `θ₀` and have the chain-rule derivative.
  set h : S → Θ → ℝ := fun s θ ↦ qValue M γ V s (μ θ s) - V s
  have hh : ∀ s, HasFDerivAt (h s) ((Dr s + γ • ∑ y, V y • DP s y).comp (Dμ s)) θ₀ :=
    fun s ↦ by
      have h1 := HasFDerivAt.comp (g := qValue M γ V s) (f := fun θ ↦ μ θ s) θ₀ (hQ s) (hμ s)
      exact h1.sub_const (V s)
  have hh0 : ∀ s, h s θ₀ = 0 := fun s ↦ by
    simp only [h, V, qValue_detValue_self, sub_self]
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun s _ ↦
    hasFDerivAt_mul_of_eq_zero (hg s) (hh s) (hh0 s)).const_mul ((1 - γ)⁻¹)
  rw [← hasFDerivAt_sub_const_iff (detObjective hM hγ0 hγ1 ρ (μ θ₀))]
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦
    detObjective_sub hM hγ0 hγ1 ρ (μ θ₀) (μ θ))

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
