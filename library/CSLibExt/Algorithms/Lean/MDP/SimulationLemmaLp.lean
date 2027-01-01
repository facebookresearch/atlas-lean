/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PerformanceDifference
public import CSLibExt.Algorithms.Lean.MDP.SimulationLemma
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The simulation lemma in weighted `L_p` norms

Two finite MDPs `M` and `M'` on the same states and actions, with the same rewards, give a
stationary stochastic policy `π` two values `V^π_M` and `V^π_{M'}`. The simulation lemma
(`stochValue_sub_stochValue_eq`) writes their difference as a value in the model `M'` whose
reward averages the one-step model error

  `e(s, a) = ∑ s', (P(s, a, s') - P'(s, a, s')) V^π_M(s')`

over the actions of `π`. This file bounds the difference in a weighted `L_p` norm, for a real
`p ≥ 1` and a nonnegative weighting `ρ` of the states:

* `sum_mul_abs_stochValue_sub_rpow_le`: `∑ ρ |V^π_M - V^π_{M'}|^p` is at most `(γ / (1 - γ))^p`
  times the sum of `d'(s, a) |e(s, a)|^p`, where `d'(s, a)` is the discounted state occupancy of
  `π` in `M'` (`occupancy`), averaged over the starting states with the weights `ρ`, times
  `π(a | s)`;
* `sum_mul_abs_stochValue_sub_rpow_le_of_le_mul`: if `d' ≤ C μ` for a weighting `μ` of the
  state-action pairs, the bound becomes `C (γ / (1 - γ))^p ∑ μ |e|^p`, a model error measured
  under `μ`. The constant `C` plays the role of a concentrability coefficient.

The proof combines the simulation lemma, the occupancy form of the value of a Markov reward
process (`sum_visitation_mul`), and Jensen's inequality for `x ↦ |x|^p`, used once over the
occupancy and once over the actions.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Matrix StochasticPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M M' : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hM' : M'.Stochastic) (hγ0 : 0 ≤ γ)
  (hγ1 : γ < 1)

-- Jensen's inequality for `x ↦ |x|^p`, `p ≥ 1`, under nonnegative weights that sum to one.
private theorem abs_sum_mul_rpow_le {ι : Type*} (s : Finset ι) {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) {p : ℝ} (hp : 1 ≤ p) :
    |∑ i ∈ s, w i * x i| ^ p ≤ ∑ i ∈ s, w i * |x i| ^ p := by
  have h1 : |∑ i ∈ s, w i * x i| ≤ ∑ i ∈ s, w i * |x i| := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    rw [abs_mul, abs_of_nonneg (hw i hi)]
  calc |∑ i ∈ s, w i * x i| ^ p ≤ (∑ i ∈ s, w i * |x i|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ ≤ ∑ i ∈ s, w i * |x i| ^ p :=
        Real.rpow_arith_mean_le_arith_mean_rpow s w (fun i => |x i|) hw hw1
          (fun i _ => abs_nonneg _) hp

-- The `p`-th power of the value of a Markov reward process is at most `(1 - γ)^{-p}` times the
-- occupancy average of the `p`-th power of the reward.
private theorem abs_mrpValue_rpow_le {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S)
    (c : S → ℝ) (s₀ : S) {p : ℝ} (hp : 1 ≤ p) :
    |mrpValue P hP hγ0 hγ1 c s₀| ^ p ≤
      (1 - γ)⁻¹ ^ p * ∑ s, visitation hP hγ0 hγ1 s₀ s * |c s| ^ p := by
  have h1γ : 0 < 1 - γ := by linarith
  have he : mrpValue P hP hγ0 hγ1 c s₀ =
      (1 - γ)⁻¹ * ∑ s, visitation hP hγ0 hγ1 s₀ s * c s := by
    rw [sum_visitation_mul hP hγ0 hγ1 c s₀, ← mul_assoc, inv_mul_cancel₀ h1γ.ne', one_mul]
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr h1γ),
    Real.mul_rpow (inv_nonneg.mpr h1γ.le) (abs_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_sum_mul_rpow_le _
    (fun s _ => visitation_nonneg hP hγ0 hγ1 s₀ s) (sum_visitation hP hγ0 hγ1 s₀) hp)
    (Real.rpow_nonneg (inv_nonneg.mpr h1γ.le) _)

include hM hM' hγ0 hγ1

/-- **Simulation lemma in a weighted $L_p$ norm.** Let $M$ and $M'$ be finite Markov decision
processes with the same rewards and transition probabilities $P$ and $P'$, let
$0 \le \gamma < 1$, and let $\pi$ be a stationary stochastic policy with value $V$ in $M$ and
value $V'$ in $M'$. Let $\rho$ be a nonnegative weighting of the states and $p \ge 1$ a real
number. Write
$$e(s,a) = \sum_{s'} \big(P(s,a,s') - P'(s,a,s')\big)\, V(s')$$
for the one-step model error, and
$$d'(s,a) = \Big(\sum_{s_0} \rho(s_0)\, d_{s_0}(s)\Big)\, \pi(a \mid s),$$
where $d_{s_0}(s) = (1-\gamma) \sum_{t \ge 0} \gamma^t\, \Pr(s_t = s \mid s_0)$ is the normalized
discounted state occupancy of $\pi$ in $M'$ from $s_0$. Then
$$\sum_{s} \rho(s)\, \lvert V(s) - V'(s) \rvert^{p} \le
\Big(\frac{\gamma}{1-\gamma}\Big)^{p} \sum_{s, a} d'(s,a)\, \lvert e(s,a) \rvert^{p}.$$

Source: derived here. Background: R. Munos, *Performance Bounds in Lp-norm for Approximate Value
Iteration*, SIAM J. Control Optim. 46(2), 2007 (not read; unverified). -/
theorem sum_mul_abs_stochValue_sub_rpow_le (hr : M.reward = M'.reward)
    (π : StochasticPolicy S A) {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) {p : ℝ} (hp : 1 ≤ p) :
    ∑ s₀, ρ s₀ * |stochValue M γ hM hγ0 hγ1 π s₀ - stochValue M' γ hM' hγ0 hγ1 π s₀| ^ p ≤
      (γ / (1 - γ)) ^ p * ∑ s, ∑ a, (∑ s₀, ρ s₀ * occupancy hM' hγ0 hγ1 π s₀ s) *
        π.prob s a *
          |∑ s', (M.prob s a s' - M'.prob s a s') * stochValue M γ hM hγ0 hγ1 π s'| ^ p := by
  have h1γ : 0 < 1 - γ := by linarith
  -- The reward of the simulation lemma is `γ` times the action average of the model error.
  have hc : ∀ s, γ * ∑ s', (policyKernel M π s s' - policyKernel M' π s s') *
      stochValue M γ hM hγ0 hγ1 π s' = γ * ∑ a, π.prob s a *
        ∑ s', (M.prob s a s' - M'.prob s a s') * stochValue M γ hM hγ0 hγ1 π s' := by
    intro s
    congr 1
    simp only [policyKernel, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  -- The bound at each starting state.
  have hpt : ∀ s₀,
      |stochValue M γ hM hγ0 hγ1 π s₀ - stochValue M' γ hM' hγ0 hγ1 π s₀| ^ p ≤
        (γ / (1 - γ)) ^ p * ∑ s, occupancy hM' hγ0 hγ1 π s₀ s * ∑ a, π.prob s a *
          |∑ s', (M.prob s a s' - M'.prob s a s') * stochValue M γ hM hγ0 hγ1 π s'| ^ p := by
    intro s₀
    have h := congrFun (stochValue_sub_stochValue_eq hM hM' hγ0 hγ1 hr π) s₀
    rw [Pi.sub_apply] at h
    rw [h]
    refine (abs_mrpValue_rpow_le hγ0 hγ1 (policyKernel_mem hM' π) _ s₀ hp).trans ?_
    rw [div_eq_mul_inv, Real.mul_rpow hγ0 (inv_nonneg.mpr h1γ.le), mul_comm (γ ^ p), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (inv_nonneg.mpr h1γ.le) _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [show occupancy hM' hγ0 hγ1 π s₀ s = visitation (policyKernel_mem hM' π) hγ0 hγ1 s₀ s
      from rfl, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (visitation_nonneg _ hγ0 hγ1 s₀ s)
    rw [hc s, abs_mul, abs_of_nonneg hγ0, Real.mul_rpow hγ0 (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (abs_sum_mul_rpow_le _ (fun a _ => π.prob_nonneg s a) (π.sum_prob s) hp)
      (Real.rpow_nonneg hγ0 _)
  -- Average over the starting states and exchange the sums.
  calc ∑ s₀, ρ s₀ * |stochValue M γ hM hγ0 hγ1 π s₀ - stochValue M' γ hM' hγ0 hγ1 π s₀| ^ p
      ≤ ∑ s₀, ρ s₀ * ((γ / (1 - γ)) ^ p * ∑ s, occupancy hM' hγ0 hγ1 π s₀ s * ∑ a, π.prob s a *
          |∑ s', (M.prob s a s' - M'.prob s a s') * stochValue M γ hM hγ0 hγ1 π s'| ^ p) :=
        Finset.sum_le_sum fun s₀ _ => mul_le_mul_of_nonneg_left (hpt s₀) (hρ s₀)
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s₀ _ => by ring

/-- **Simulation lemma in a weighted $L_p$ norm, under a concentrability bound.** Let $M$ and $M'$
be finite Markov decision processes with the same rewards and transition probabilities $P$ and
$P'$, let $0 \le \gamma < 1$, and let $\pi$ be a stationary stochastic policy with value $V$ in $M$
and value $V'$ in $M'$. Let $\rho$ be a nonnegative weighting of the states and $p \ge 1$ a real
number. Write $e(s,a) = \sum_{s'} (P(s,a,s') - P'(s,a,s'))\, V(s')$ for the one-step model error,
and $d'(s,a) = \big(\sum_{s_0} \rho(s_0)\, d_{s_0}(s)\big)\, \pi(a \mid s)$, where
$d_{s_0}(s) = (1-\gamma) \sum_{t \ge 0} \gamma^t\, \Pr(s_t = s \mid s_0)$ is the normalized
discounted state occupancy of $\pi$ in $M'$ from $s_0$. Let $\mu$ be a weighting of the
state-action pairs and $C$ a real number with $d'(s,a) \le C\,\mu(s,a)$ for every state $s$ and
action $a$. Then
$$\sum_{s} \rho(s)\, \lvert V(s) - V'(s) \rvert^{p} \le
C \Big(\frac{\gamma}{1-\gamma}\Big)^{p} \sum_{s, a} \mu(s,a)\, \lvert e(s,a) \rvert^{p}.$$

Source: derived here. Background: R. Munos, *Performance Bounds in Lp-norm for Approximate Value
Iteration*, SIAM J. Control Optim. 46(2), 2007 (not read; unverified). -/
theorem sum_mul_abs_stochValue_sub_rpow_le_of_le_mul (hr : M.reward = M'.reward)
    (π : StochasticPolicy S A) {ρ : S → ℝ} (hρ : ∀ s, 0 ≤ ρ s) {p : ℝ} (hp : 1 ≤ p)
    {μ : S → A → ℝ} {C : ℝ}
    (hC : ∀ s a, (∑ s₀, ρ s₀ * occupancy hM' hγ0 hγ1 π s₀ s) * π.prob s a ≤ C * μ s a) :
    ∑ s₀, ρ s₀ * |stochValue M γ hM hγ0 hγ1 π s₀ - stochValue M' γ hM' hγ0 hγ1 π s₀| ^ p ≤
      C * (γ / (1 - γ)) ^ p * ∑ s, ∑ a, μ s a *
        |∑ s', (M.prob s a s' - M'.prob s a s') * stochValue M γ hM hγ0 hγ1 π s'| ^ p := by
  refine (sum_mul_abs_stochValue_sub_rpow_le hM hM' hγ0 hγ1 hr π hρ hp).trans ?_
  rw [mul_comm C, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (div_nonneg hγ0 (by linarith)) _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hC s a) (Real.rpow_nonneg (abs_nonneg _) _)

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
