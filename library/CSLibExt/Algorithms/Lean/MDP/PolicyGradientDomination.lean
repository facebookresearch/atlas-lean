/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PolicyGradient
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# From positive weights, a policy is optimal exactly when no mixture improves it to first order

For a finite discounted MDP, a stochastic policy `π` and initial weights `μ`, this file proves that
the objective `V^π(μ) = ∑ s, μ s * V^π(s)` (`policyObjective`) changes to first order at `t = 0`
along the mixtures `π_t = (1 - t) π + t τ` (`mix`) at the rate `D(τ) = ∑ s, m(s) ∑ a, τ(a | s)
A^π(s, a)`, where `m` are the discounted visits of `π` from `μ` and `A^π` its advantage. When `μ` is
positive, the gap `V^{π'}(ρ) - V^π(ρ)` to any policy `π'` from nonnegative weights `ρ` is at most `κ
G`, where `G = max_τ D(τ) = ∑ s, m(s) max_a A^π(s, a)` and `κ` is the maximum over states of the
ratio of the discounted visits of `π'` from `ρ` to those of `π` from `μ` (`0` if there are no
states). For positive `μ`, `D(τ) ≤ 0` for every `τ` exactly when no policy has a larger value at any
state; the value of `π` is then the optimal value.

## Main statements

* `hasDerivWithinAt_policyObjective_mix`: the right derivative of `t ↦ V^{π_t}(μ)` at `0`.
* `policyObjective_sub_le_mul_iSup_advantage`: the domination bound and the characterization of
  optimal policies by first-order stationarity.

## Implementation notes

The mixture is defined for `t ∈ [0, 1]` only, so the derivative is taken within `[0, 1]` of the
function that clamps `t` to `[0, 1]` (`Set.projIcc`). Both statements come from the performance
difference identity `performance_difference_initial`; the derivative uses the continuity of the
occupancy in the policy (`tendsto_occupancy_of_tendsto`). For the converse of the
characterization, `π` is compared with a policy that is greedy for its advantage, whose visits
from `μ` are at least `μ`.

## References

* A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of Policy Gradient Methods:
  Optimality, Approximation, and Distribution Shift*, Journal of Machine Learning Research 22(98),
  1–76, 2021, equation (7), p. 12, and Lemma 4 (gradient domination), statement p. 13, proof p. 14;
  arXiv:1908.00261v5, Lemma 4.1, pp. 14–15 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

open Finset Filter Topology StochasticPolicy Set Convexity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
  {M : MDP S A ℝ} {γ : ℝ} (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

include hM hγ0 hγ1

/-- **First-order change of the value along a mixture of policies.** Let a Markov decision process
have finitely many states, a finite set of actions, real rewards $r(s, a)$ and transition
probabilities $P(s' \mid s, a)$, and let $0 \le \gamma < 1$. For a stochastic policy $\pi$, which
gives each state $s$ a probability vector $\pi(\cdot \mid s)$ on the actions, let $V^\pi$ be its
value, $Q^\pi(s, a) = r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\pi(s')$ and
$A^\pi(s, a) = Q^\pi(s, a) - V^\pi(s)$. For real weights $\mu$ on the states let
$V^\pi(\mu) = \sum_s \mu(s) V^\pi(s)$, and let
$m(s) = \sum_{s_0} \mu(s_0) \sum_{t \ge 0} \gamma^t \Pr^\pi(S_t = s \mid S_0 = s_0)$ be the
discounted visits to $s$ of the chain that follows $\pi$. For policies $\pi$ and $\bar\pi$ and
$0 \le t \le 1$, let $\pi_t$ be the policy with
$\pi_t(a \mid s) = (1 - t)\, \pi(a \mid s) + t\, \bar\pi(a \mid s)$. Then the function
$t \mapsto V^{\pi_t}(\mu)$ on $[0, 1]$ has at $t = 0$ the right derivative
$$D(\bar\pi) = \sum_s m(s) \sum_a \bar\pi(a \mid s)\, A^\pi(s, a).$$

Source: the rate $D(\bar\pi)$, the inner product of $\bar\pi - \pi$ with the gradient of
$\pi \mapsto V^\pi(\mu)$, is A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of
Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, Journal of Machine
Learning Research 22(98), 1–76, 2021, equation (7), p. 12, with the proof of Lemma 4, p. 14 (not
read; unverified). Derived here: that it is the right derivative along the mixtures, and the
proof. -/
theorem hasDerivWithinAt_policyObjective_mix (μ : S → ℝ) (π τ : StochasticPolicy S A) :
    HasDerivWithinAt
      (fun t ↦ policyObjective hM hγ0 hγ1 μ
        (mix (projIcc (0 : ℝ) 1 zero_le_one t) (projIcc (0 : ℝ) 1 zero_le_one t).2.1
          (projIcc (0 : ℝ) 1 zero_le_one t).2.2 π τ))
      (∑ s, ((1 - γ)⁻¹ * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 π s₀ s) *
        ∑ a, τ.prob s a * advantage hM hγ0 hγ1 π s a)
      (Icc 0 1) 0 := by
  set p : ℝ → Icc (0 : ℝ) 1 := projIcc (0 : ℝ) 1 zero_le_one with hp
  set πt : ℝ → StochasticPolicy S A := fun t ↦ mix (p t) (p t).2.1 (p t).2.2 π τ with hπt
  have hdiff : ∀ t, policyObjective hM hγ0 hγ1 μ (πt t) - policyObjective hM hγ0 hγ1 μ π =
      (p t : ℝ) * ∑ s, ((1 - γ)⁻¹ * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (πt t) s₀ s) *
        ∑ a, τ.prob s a * advantage hM hγ0 hγ1 π s a := fun t ↦ by
    unfold policyObjective
    rw [performance_difference_initial hM hγ0 hγ1 π (πt t) μ, mul_sum, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [hπt, sum_mix_prob_mul_advantage]
    ring
  have h0 : πt 0 = π := funext fun s ↦ StdSimplex.ext (by simp [hπt, hp, mix])
  have hpc : Continuous fun t ↦ (p t : ℝ) := continuous_subtype_val.comp continuous_projIcc
  have hG : Tendsto (fun t ↦ ∑ s, ((1 - γ)⁻¹ * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 (πt t) s₀ s) *
        ∑ a, τ.prob s a * advantage hM hγ0 hγ1 π s a) (𝓝[Icc 0 1 \ {0}] 0)
      (𝓝 (∑ s, ((1 - γ)⁻¹ * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 π s₀ s) *
        ∑ a, τ.prob s a * advantage hM hγ0 hγ1 π s a)) := by
    refine tendsto_finsetSum _ fun s _ ↦ (((tendsto_finsetSum _ fun s₀ _ ↦
      (tendsto_occupancy_of_tendsto hM hγ0 hγ1 (fun s a ↦ ?_) s₀ s).const_mul _).const_mul
        _).mul_const _)
    have hc : Continuous fun t ↦ (1 - (p t : ℝ)) * π.prob s a + (p t : ℝ) * τ.prob s a :=
      ((continuous_const.sub hpc).mul continuous_const).add (hpc.mul continuous_const)
    have h : Tendsto (fun t ↦ (1 - (p t : ℝ)) * π.prob s a + (p t : ℝ) * τ.prob s a)
        (𝓝[Icc 0 1 \ {0}] 0) _ := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [hπt, mix_prob, hp] using h
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hG.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpt : (p t : ℝ) = t := by rw [hp, projIcc_of_mem _ ht.1]
  have ht0 : t ≠ 0 := ht.2
  change _ = slope (fun t ↦ policyObjective hM hγ0 hγ1 μ (πt t)) 0 t
  rw [slope_def_field, h0, hdiff t, hpt, sub_zero, mul_div_cancel_left₀ _ ht0]

/-- **For a finite Markov decision process with discount $0 \le \gamma < 1$ and initial weights that
are positive at every state, a policy is optimal exactly when no mixture improves it to first order,
and the largest first-order rate multiplied by the maximum ratio of discounted visits bounds its gap
to every policy for nonnegative evaluation weights.** Let a Markov decision process have finitely
many states, a finite set of actions, real rewards $r(s, a)$ and transition probabilities $P(s' \mid
s, a)$, and let $0 \le \gamma < 1$. For a stochastic policy $\pi$, which gives each state $s$ a
probability vector $\pi(\cdot \mid s)$ on the actions, let $V^\pi$ be its value, $Q^\pi(s, a) = r(s,
a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^\pi(s')$ and $A^\pi(s, a) = Q^\pi(s, a) - V^\pi(s)$. For
weights $\rho$ on the states let $V^\pi(\rho) = \sum_s \rho(s) V^\pi(s)$ and $m^\pi_\rho(s) =
\sum_{s_0} \rho(s_0) \sum_{t \ge 0} \gamma^t \Pr^\pi(S_t = s \mid S_0 = s_0)$, the discounted visits
to $s$ of the chain that follows $\pi$. Fix a policy $\pi$ and weights $\mu$ with $\mu(s) > 0$ for
every state $s$, write $m = m^\pi_\mu$, and let $$D(\bar\pi) = \sum_s m(s) \sum_a \bar\pi(a \mid
s)\, A^\pi(s, a), \qquad G = \sum_s m(s) \max_a A^\pi(s, a).$$ Then:

1. $G \ge 0$, $D(\bar\pi) \le G$ for every policy $\bar\pi$, and $D(\bar\pi) = G$ for some
   deterministic policy $\bar\pi$, so that $G$ is the largest value of $D$;
2. for all weights $\rho \ge 0$ and every policy $\pi'$, $V^{\pi'}(\rho) - V^\pi(\rho) \le \kappa\,
   G$ with $\kappa = \max_s \frac{m^{\pi'}_\rho(s)}{m(s)}$, and $\kappa \le \max_s
   \frac{m^{\pi'}_\rho(s)}{\mu(s)}$, where both maxima over states are read as $0$ if there are no
   states;
3. $D(\bar\pi) \le 0$ for every policy $\bar\pi$ if and only if $V^{\pi'}(s) \le V^\pi(s)$ for
   every policy $\pi'$ and every state $s$; and then $V^\pi$ is the optimal value $V^*$, the unique
   solution of $V^*(s) = \max_a \bigl(r(s, a) + \gamma \sum_{s'} P(s' \mid s, a)\, V^*(s')\bigr)$.

Source: items 1 and 2 are A. Agarwal, S. M. Kakade, J. D. Lee and G. Mahajan, *On the Theory of
Policy Gradient Methods: Optimality, Approximation, and Distribution Shift*, Journal of Machine
Learning Research 22(98), 1–76, 2021, Lemma 4 (gradient domination), statement p. 13, proof p. 14;
arXiv:1908.00261v5, Lemma 4.1, pp. 14–15 (not read; unverified), stated there for an optimal policy
$\pi'$, with a proof that does not use its optimality; the implication of item 3 from $D \le 0$ to
optimality is stated there as a consequence of the lemma (not read; unverified). Derived here: the
converse implication of item 3 and that $V^\pi$ is then the optimal value, with their proofs. -/
theorem policyObjective_sub_le_mul_iSup_advantage (μ : S → ℝ) (hμ : ∀ s, 0 < μ s)
    (π : StochasticPolicy S A) :
    let m : StochasticPolicy S A → (S → ℝ) → S → ℝ := fun π' ρ s ↦
      (1 - γ)⁻¹ * ∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 π' s₀ s
    let D : StochasticPolicy S A → ℝ := fun τ ↦
      ∑ s, m π μ s * ∑ a, τ.prob s a * advantage hM hγ0 hγ1 π s a
    let G := ∑ s, m π μ s * ⨆ a, advantage hM hγ0 hγ1 π s a
    (0 ≤ G ∧ (∀ τ, D τ ≤ G) ∧ ∃ σ : S → A, D (ofDet σ) = G) ∧
    (∀ ρ : S → ℝ, (∀ s, 0 ≤ ρ s) → ∀ π' : StochasticPolicy S A,
      policyObjective hM hγ0 hγ1 ρ π' - policyObjective hM hγ0 hγ1 ρ π ≤
          (⨆ s, m π' ρ s / m π μ s) * G ∧
        (⨆ s, m π' ρ s / m π μ s) ≤ ⨆ s, m π' ρ s / μ s) ∧
    ((∀ τ, D τ ≤ 0) ↔ ∀ π' : StochasticPolicy S A, ∀ s,
      stochValue M γ hM hγ0 hγ1 π' s ≤ stochValue M γ hM hγ0 hγ1 π s) ∧
    ((∀ τ, D τ ≤ 0) → ∀ s, stochValue M γ hM hγ0 hγ1 π s =
      haveI : Nonempty A := (π s).nonempty
      optimalValue M γ hM hγ0 hγ1 s) := by
  classical
  intro m D G
  have hγ' : 0 < 1 - γ := by linarith
  have hadv_le : ∀ s a, advantage hM hγ0 hγ1 π s a ≤ ⨆ a, advantage hM hγ0 hγ1 π s a :=
    fun s a ↦ le_ciSup (Finite.bddAbove_range _) a
  have havg_le : ∀ (π' : StochasticPolicy S A) s,
      ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a ≤ ⨆ a, advantage hM hγ0 hγ1 π s a := by
    intro π' s
    calc ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a
        ≤ ∑ a, π'.prob s a * ⨆ a, advantage hM hγ0 hγ1 π s a :=
          sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hadv_le s a) (π'.prob_nonneg s a)
      _ = ⨆ a, advantage hM hγ0 hγ1 π s a := by rw [← sum_mul, π'.sum_prob, one_mul]
  have hsup_nonneg : ∀ s, 0 ≤ ⨆ a, advantage hM hγ0 hγ1 π s a := fun s ↦
    (sum_prob_mul_advantage hM hγ0 hγ1 π s).symm.le.trans (havg_le π s)
  have hm_nonneg : ∀ π' ρ, (∀ s, 0 ≤ ρ s) → ∀ s, 0 ≤ m π' ρ s := fun π' ρ hρ s ↦
    mul_nonneg (inv_nonneg.2 hγ'.le) (sum_nonneg fun s₀ _ ↦
      mul_nonneg (hρ s₀) (occupancy_nonneg hM hγ0 hγ1 π' s₀ s))
  have hμ0 : ∀ s, 0 ≤ μ s := fun s ↦ (hμ s).le
  -- The visits from `μ` are at least `μ`, under every policy.
  have hm_ge : ∀ π' s, μ s ≤ m π' μ s := fun π' s ↦ by
    have h1 : μ s * (1 - γ) ≤ ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 π' s₀ s := by
      refine le_trans ?_ (single_le_sum (f := fun s₀ ↦ μ s₀ * occupancy hM hγ0 hγ1 π' s₀ s)
        (fun s₀ _ ↦ mul_nonneg (hμ0 s₀) (occupancy_nonneg hM hγ0 hγ1 π' s₀ s)) (mem_univ s))
      exact mul_le_mul_of_nonneg_left
        (one_sub_le_visitation_self (policyKernel_mem hM π') hγ0 hγ1 s) (hμ0 s)
    change μ s ≤ (1 - γ)⁻¹ * ∑ s₀, μ s₀ * occupancy hM hγ0 hγ1 π' s₀ s
    rw [le_inv_mul_iff₀ hγ']
    linarith
  have hm_pos : ∀ s, 0 < m π μ s := fun s ↦ (hμ s).trans_le (hm_ge π s)
  -- The first item.
  have hD_le : ∀ τ, D τ ≤ G := fun τ ↦ sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_left (havg_le τ s) (hm_nonneg π μ hμ0 s)
  have hG0 : 0 ≤ G := sum_nonneg fun s _ ↦ mul_nonneg (hm_nonneg π μ hμ0 s) (hsup_nonneg s)
  have hσ : ∀ s, ∃ a, advantage hM hγ0 hγ1 π s a = ⨆ a, advantage hM hγ0 hγ1 π s a := fun s ↦ by
    have : Nonempty A := (π s).nonempty
    exact exists_eq_ciSup_of_finite
  choose σ hσ using hσ
  have hDσ : D (ofDet σ) = G := sum_congr rfl fun s _ ↦ by
    simp only [ofDet_prob, ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hσ s]
  -- The second item.
  have hbound : ∀ ρ : S → ℝ, (∀ s, 0 ≤ ρ s) → ∀ π' : StochasticPolicy S A,
      policyObjective hM hγ0 hγ1 ρ π' - policyObjective hM hγ0 hγ1 ρ π ≤
          (⨆ s, m π' ρ s / m π μ s) * G ∧
        (⨆ s, m π' ρ s / m π μ s) ≤ ⨆ s, m π' ρ s / μ s := by
    intro ρ hρ π'
    have hκs : ∀ s, m π' ρ s ≤ (⨆ s, m π' ρ s / m π μ s) * m π μ s := fun s ↦
      (div_le_iff₀ (hm_pos s)).1
        (le_ciSup (f := fun s ↦ m π' ρ s / m π μ s) (Finite.bddAbove_range _) s)
    refine ⟨?_, ciSup_mono (Finite.bddAbove_range _) fun s ↦
      div_le_div_of_nonneg_left (hm_nonneg π' ρ hρ s) (hμ s) (hm_ge π s)⟩
    unfold policyObjective
    rw [performance_difference_initial hM hγ0 hγ1 π π' ρ, mul_sum]
    calc ∑ s, (1 - γ)⁻¹ * ((∑ s₀, ρ s₀ * occupancy hM hγ0 hγ1 π' s₀ s) *
          ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a)
        = ∑ s, m π' ρ s * ∑ a, π'.prob s a * advantage hM hγ0 hγ1 π s a :=
          sum_congr rfl fun s _ ↦ by simp only [m]; ring
      _ ≤ ∑ s, m π' ρ s * ⨆ a, advantage hM hγ0 hγ1 π s a := sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (havg_le π' s) (hm_nonneg π' ρ hρ s)
      _ ≤ ∑ s, (⨆ s, m π' ρ s / m π μ s) * m π μ s * ⨆ a, advantage hM hγ0 hγ1 π s a :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_right (hκs s) (hsup_nonneg s)
      _ = (⨆ s, m π' ρ s / m π μ s) * G := by
          simp only [G, mul_sum]
          exact sum_congr rfl fun s _ ↦ by ring
  -- The third item: first-order stationarity gives optimality.
  have hle_of : (∀ τ, D τ ≤ 0) → ∀ π' : StochasticPolicy S A, ∀ s,
      stochValue M γ hM hγ0 hγ1 π' s ≤ stochValue M γ hM hγ0 hγ1 π s := fun hstat π' s ↦ by
    have hG : G = 0 := le_antisymm (hDσ ▸ hstat (ofDet σ)) hG0
    have h := (hbound (Pi.single s 1)
      (fun s' ↦ (Pi.single_nonneg.2 zero_le_one : (0 : S → ℝ) ≤ Pi.single s 1) s') π').1
    rw [hG, mul_zero] at h
    simpa [policyObjective, Pi.single_apply] using h
  -- Conversely, if no policy beats `π`, the greedy policy for its advantage does not either.
  have hgap : policyObjective hM hγ0 hγ1 μ (ofDet σ) - policyObjective hM hγ0 hγ1 μ π =
      ∑ s, m (ofDet σ) μ s * ⨆ a, advantage hM hγ0 hγ1 π s a := by
    unfold policyObjective
    rw [performance_difference_initial hM hγ0 hγ1 π (ofDet σ) μ, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [ofDet_prob, ite_mul, one_mul, zero_mul, sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hσ s, m]
    ring
  have hconv : (∀ π' : StochasticPolicy S A, ∀ s,
      stochValue M γ hM hγ0 hγ1 π' s ≤ stochValue M γ hM hγ0 hγ1 π s) → G = 0 := by
    intro hopt
    have h1 : policyObjective hM hγ0 hγ1 μ (ofDet σ) - policyObjective hM hγ0 hγ1 μ π ≤ 0 := by
      unfold policyObjective
      rw [← sum_sub_distrib]
      exact sum_nonpos fun s _ ↦ by
        rw [← mul_sub]
        exact mul_nonpos_of_nonneg_of_nonpos (hμ0 s) (sub_nonpos.2 (hopt _ s))
    have hnn : ∀ s ∈ Finset.univ, 0 ≤ μ s * ⨆ a, advantage hM hγ0 hγ1 π s a := fun s _ ↦
      mul_nonneg (hμ0 s) (hsup_nonneg s)
    have h2 : ∑ s, μ s * ⨆ a, advantage hM hγ0 hγ1 π s a = 0 := by
      rw [hgap] at h1
      refine le_antisymm (le_trans (sum_le_sum fun s _ ↦ ?_) h1) (sum_nonneg hnn)
      exact mul_le_mul_of_nonneg_right (hm_ge (ofDet σ) s) (hsup_nonneg s)
    have h3 : ∀ s, ⨆ a, advantage hM hγ0 hγ1 π s a = 0 := fun s ↦
      (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg hnn).1 h2 s (mem_univ s))).resolve_left
        (hμ s).ne'
    simp only [G, h3, mul_zero, sum_const_zero]
  refine ⟨⟨hG0, hD_le, σ, hDσ⟩, hbound,
    ⟨hle_of, fun hopt τ ↦ (hD_le τ).trans (hconv hopt).le⟩, fun hstat s ↦ ?_⟩
  have : Nonempty A := (π s).nonempty
  change stochValue M γ hM hγ0 hγ1 π s = optimalValue M γ hM hγ0 hγ1 s
  refine le_antisymm (stochValue_le_optimalValue hM hγ0 hγ1 π s) ?_
  have h := hle_of hstat (ofDet (greedy M γ (optimalValue M γ hM hγ0 hγ1))) s
  rwa [stochValue_ofDet, policyValue_greedy] at h

end Cslib.Algorithms.Lean.MarkovDecision.Simplex
