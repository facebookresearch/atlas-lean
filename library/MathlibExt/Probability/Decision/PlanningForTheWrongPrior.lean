/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.MarkovMixing
import MathlibExt.Probability.FiniteStatisticalDistance

/-! # A good policy for the wrong prior

An agent does not know which of several problems it faces. It assigns them probabilities, a prior,
and uses a policy that is best on average for this prior. What does it lose if the prior is wrong?

There is a finite set of problems and a set of policies, and $V(\theta, \pi)$ is the mean total
reward of the policy $\pi$ on the problem $\theta$; no model of the problems is needed. For a prior
$\rho$, $V(\rho, \pi) = \sum_\theta \rho(\theta) V(\theta, \pi)$, and with an upper bound
$V^*(\theta)$ of the values on $\theta$, the regret is
$R(\theta, \pi) = V^*(\theta) - V(\theta, \pi)$ and $R(\rho, \pi)$ its mean.

* `value_sub_value_le_tvDist`: a policy that is best, up to $\varepsilon$, for a prior $\hat\rho$
  loses at most $2H\,\mathrm{TV}(\rho, \hat\rho) + \varepsilon$ against any policy under the true
  prior $\rho$, when the values lie in $[0, H]$.
* `regret_le_mul_regret`: if $\rho \le C\hat\rho$, then $R(\rho, \pi) \le C R(\hat\rho, \pi)$ for
  every policy, and $R(\theta, \pi) \le R(\hat\rho, \pi)/\hat\rho(\theta)$ on each problem that
  $\hat\rho$ charges.
* `wrong_prior_examples`: both bounds are attained, the first at every total variation distance up
  to $1/2$ and the second for every ratio $C \ge 1$, and the best policy for a prior that excludes a
  problem can have the largest regret on it.

**Reading.** A policy that is best on average over one distribution of problems is nearly best on
average over another one that is close in total variation. For the regret, the largest ratio of the
two priors counts: a prior that gives every problem at least $\delta > 0$ bounds the regret on each
problem by $1/\delta$ times the mean regret, while a prior that excludes the true problem gives no
bound on it. Nothing is claimed on learning the prior or on infinitely many problems.

## References

* M. Simchowitz et al., *Bayesian decision-making under misspecified priors with applications to
  meta-learning*, NeurIPS 2021 (not read; unverified)
-/

@[expose] public section

open Finset
open MathlibExt.Probability.FiniteProbability (expectation)
open MathlibExt.Probability.MarkovMixing (tvDist)

namespace MathlibExt.Probability.Decision.PlanningForTheWrongPrior

variable {Θ P : Type*} [Fintype Θ]

/-- **If a policy $\hat\pi$ is within $\varepsilon$ of the best mean value for the weights
$\hat\rho$, then for every policy $\pi$ and all weights $\rho$, the loss
$V(\rho, \pi) - V(\rho, \hat\pi)$ is at most
$\sum_\theta (\rho - \hat\rho)(\theta)\, (V(\theta, \pi) - V(\theta, \hat\pi)) + \varepsilon$, and
this is at most $2H\, \mathrm{TV}(\rho, \hat\rho) + \varepsilon$ when every value lies in
$[0, H]$.** Let $\Theta$ be a finite set of problems and $P$ a set of policies, and let
$V(\theta, \pi)$ be the mean total reward of the policy $\pi$ on the problem $\theta$. For weights
$\rho$ on $\Theta$, a prior when they are nonnegative of total mass $1$, write
$V(\rho, \pi) = \sum_\theta \rho(\theta)\, V(\theta, \pi)$. Let $\hat\rho$ and $\rho$ be real
weights on $\Theta$, for instance the prior used by the agent and the true prior, let $\varepsilon$
be a real number and $\hat\pi$ a policy that is $\varepsilon$-best for $\hat\rho$, that is
$V(\hat\rho, \pi) \le V(\hat\rho, \hat\pi) + \varepsilon$ for every policy $\pi$, with
$\varepsilon = 0$ for a best policy. Write
$\mathrm{TV}(\rho, \hat\rho) = \frac12 \sum_\theta |\rho(\theta) - \hat\rho(\theta)|$. Then for
every policy $\pi$:

1. $V(\rho, \pi) - V(\rho, \hat\pi)$ is at most
   $\sum_\theta (\rho - \hat\rho)(\theta)\, (V(\theta, \pi) - V(\theta, \hat\pi)) + \varepsilon$;
2. if $0 \le V(\theta, \sigma) \le H$ for every problem $\theta$ and policy $\sigma$, then
   $V(\rho, \pi) - V(\rho, \hat\pi) \le 2H\, \mathrm{TV}(\rho, \hat\rho) + \varepsilon$.

Source: derived here. Background: M. Simchowitz et al., *Bayesian decision-making under misspecified
priors with applications to meta-learning*, NeurIPS 2021 (not read; unverified). -/
theorem value_sub_value_le_tvDist {V : Θ → P → ℝ} {ρ ρ' : Θ → ℝ} {ε : ℝ} {π' : P}
    (hbest : ∀ π, expectation ρ' (fun θ ↦ V θ π) ≤ expectation ρ' (fun θ ↦ V θ π') + ε)
    (π : P) :
    expectation ρ (fun θ ↦ V θ π) - expectation ρ (fun θ ↦ V θ π') ≤
      ∑ θ, (ρ θ - ρ' θ) * (V θ π - V θ π') + ε ∧
    ∀ H : ℝ, (∀ θ π, 0 ≤ V θ π ∧ V θ π ≤ H) →
      expectation ρ (fun θ ↦ V θ π) - expectation ρ (fun θ ↦ V θ π') ≤
        2 * H * tvDist ρ ρ' + ε := by
  -- The loss is the gap on the true prior, which is the gap on the other prior, at most `ε`, plus
  -- the gap weighted by the difference of the priors.
  have hsplit : expectation ρ (fun θ ↦ V θ π) - expectation ρ (fun θ ↦ V θ π') =
      ∑ θ, (ρ θ - ρ' θ) * (V θ π - V θ π') +
        (expectation ρ' (fun θ ↦ V θ π) - expectation ρ' (fun θ ↦ V θ π')) := by
    simp only [expectation, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun θ _ ↦ by ring
  have h1 : expectation ρ (fun θ ↦ V θ π) - expectation ρ (fun θ ↦ V θ π') ≤
      ∑ θ, (ρ θ - ρ' θ) * (V θ π - V θ π') + ε := by
    rw [hsplit]
    linarith [hbest π]
  refine ⟨h1, fun H hV ↦ h1.trans ?_⟩
  have hd : ∀ θ, |V θ π - V θ π'| ≤ H := fun θ ↦ by
    rw [abs_le]
    constructor <;> linarith [hV θ π, hV θ π']
  have hb := MathlibExt.Probability.FiniteStatisticalDistance.abs_score_difference_le ρ ρ'
    (fun θ ↦ V θ π - V θ π') hd
  have e : ∑ θ, (ρ θ - ρ' θ) * (V θ π - V θ π') =
      (∑ θ, ρ θ * (V θ π - V θ π')) - ∑ θ, ρ' θ * (V θ π - V θ π') := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun θ _ ↦ by ring
  rw [e]
  linarith [le_abs_self ((∑ θ, ρ θ * (V θ π - V θ π')) - ∑ θ, ρ' θ * (V θ π - V θ π'))]

/-- **If the regret $R(\theta, \pi) = V^*(\theta) - V(\theta, \pi)$ is nonnegative and
$\rho(\theta) \le C\, \hat\rho(\theta)$ for every problem, then
$R(\rho, \pi) \le C\, R(\hat\rho, \pi)$; for nonnegative weights $\hat\rho$ and a problem $\theta$
with $\hat\rho(\theta) > 0$, $R(\theta, \pi) \le R(\hat\rho, \pi)/\hat\rho(\theta)$.** Let $\Theta$
be a finite set of problems and $P$ a set of policies, let $V(\theta, \pi)$ be the mean total reward
of the policy $\pi$ on the problem $\theta$, and let $V^*(\theta) \ge V(\theta, \pi)$ for every
policy, for instance the best value on $\theta$. The regret is
$R(\theta, \pi) = V^*(\theta) - V(\theta, \pi)$, and for real weights $\rho$ on $\Theta$ the
weighted regret is $R(\rho, \pi) = \sum_\theta \rho(\theta)\, R(\theta, \pi)$, the mean regret when
$\rho$ is a prior. For every policy $\pi$:

1. if $\rho(\theta) \le C\, \hat\rho(\theta)$ for every $\theta$, then
   $R(\rho, \pi) \le C\, R(\hat\rho, \pi)$;
2. if $\hat\rho \ge 0$ and $\hat\rho(\theta) > 0$, then
   $R(\theta, \pi) \le R(\hat\rho, \pi)/\hat\rho(\theta)$.

So a policy of small mean regret for $\hat\rho$ has small mean regret for every prior that
$\hat\rho$ covers, and on every problem that $\hat\rho$ charges.

Source: derived here. Background: M. Simchowitz et al., *Bayesian decision-making under misspecified
priors with applications to meta-learning*, NeurIPS 2021 (not read; unverified). -/
theorem regret_le_mul_regret {V : Θ → P → ℝ} {Vstar : Θ → ℝ} (hV : ∀ θ π, V θ π ≤ Vstar θ)
    {ρ ρ' : Θ → ℝ} (π : P) :
    (∀ C : ℝ, (∀ θ, ρ θ ≤ C * ρ' θ) →
      expectation ρ (fun θ ↦ Vstar θ - V θ π) ≤
        C * expectation ρ' (fun θ ↦ Vstar θ - V θ π)) ∧
    ((∀ θ, 0 ≤ ρ' θ) → ∀ θ, 0 < ρ' θ →
      Vstar θ - V θ π ≤ expectation ρ' (fun θ ↦ Vstar θ - V θ π) / ρ' θ) := by
  have hR : ∀ θ, 0 ≤ Vstar θ - V θ π := fun θ ↦ sub_nonneg.2 (hV θ π)
  refine ⟨fun C hC ↦ ?_, fun hρ' θ hθ ↦ ?_⟩
  · simp only [expectation, mul_sum]
    exact sum_le_sum fun θ _ ↦ by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC θ) (hR θ)
  · rw [le_div_iff₀ hθ, mul_comm]
    exact single_le_sum (f := fun θ ↦ ρ' θ * (Vstar θ - V θ π))
      (fun θ _ ↦ mul_nonneg (hρ' θ) (hR θ)) (mem_univ θ)

/-- **Both bounds are attained: for two problems and two policies with values $H[\theta = \pi]$,
$H \ge 0$, the priors $(1/2 + t, 1/2 - t)$ and $(1/2, 1/2)$ give a loss equal to $2H$ times their
total variation distance $t$, for every $t \in [0, 1/2]$; the priors $(1, 0)$ and $(1/C, 1 - 1/C)$
give a regret ratio equal to $C$, for every $C \ge 1$; and the best policy for the prior $(1, 0)$,
which excludes the second problem, has regret $H$ on it.** The problems and the policies are
numbered $0$ and $1$, and the policy $\pi$ has the value $H$ on the problem $\pi$ and $0$ on the
other one; the regret is taken with $V^* = H$. Write $\rho_t = (1/2 + t, 1/2 - t)$,
$\hat\rho = \rho_0 = (1/2, 1/2)$, $\rho_C' = (1/C, 1 - 1/C)$ and $\rho^\circ = (1, 0)$. Then:

1. every value lies in $[0, H]$;
2. the policy $1$ is best for $\hat\rho$;
3. for $0 \le t \le 1/2$, $\mathrm{TV}(\rho_t, \hat\rho) = t$ and
   $V(\rho_t, 0) - V(\rho_t, 1) = 2H\, \mathrm{TV}(\rho_t, \hat\rho)$;
4. for $C \ge 1$, $\rho^\circ \le C \rho_C'$ and $R(\rho^\circ, 1) = C\, R(\rho_C', 1)$, and for
   $C \ge 2$ the policy $1$ is best for $\rho_C'$;
5. the policy $0$ is best for $\rho^\circ$;
6. $R(\rho^\circ, 0) = 0$;
7. $R(1, 0) = H$.

Source: derived here. Background: M. Simchowitz et al., *Bayesian decision-making under misspecified
priors with applications to meta-learning*, NeurIPS 2021 (not read; unverified). -/
theorem wrong_prior_examples {H : ℝ} (hH : 0 ≤ H) :
    let V : Fin 2 → Fin 2 → ℝ := fun θ π ↦ if θ = π then H else 0
    let ρt : ℝ → Fin 2 → ℝ := fun t ↦ ![1 / 2 + t, 1 / 2 - t]
    let ρC : ℝ → Fin 2 → ℝ := fun C ↦ ![1 / C, 1 - 1 / C]
    let ρ₀ : Fin 2 → ℝ := ![1, 0]
    (∀ θ π, 0 ≤ V θ π ∧ V θ π ≤ H) ∧
    (∀ π, expectation (ρt 0) (fun θ ↦ V θ π) ≤ expectation (ρt 0) (fun θ ↦ V θ 1)) ∧
    (∀ t, 0 ≤ t → t ≤ 1 / 2 → tvDist (ρt t) (ρt 0) = t ∧
      expectation (ρt t) (fun θ ↦ V θ 0) - expectation (ρt t) (fun θ ↦ V θ 1) =
        2 * H * tvDist (ρt t) (ρt 0)) ∧
    (∀ C, 1 ≤ C → (∀ θ, ρ₀ θ ≤ C * ρC C θ) ∧
      expectation ρ₀ (fun θ ↦ H - V θ 1) = C * expectation (ρC C) (fun θ ↦ H - V θ 1) ∧
      (2 ≤ C → ∀ π, expectation (ρC C) (fun θ ↦ V θ π) ≤ expectation (ρC C) (fun θ ↦ V θ 1))) ∧
    (∀ π, expectation ρ₀ (fun θ ↦ V θ π) ≤ expectation ρ₀ (fun θ ↦ V θ 0)) ∧
    expectation ρ₀ (fun θ ↦ H - V θ 0) = 0 ∧ H - V 1 0 = H := by
  intro V ρt ρC ρ₀
  refine ⟨fun θ π ↦ ?_, fun π ↦ ?_, fun t ht0 ht1 ↦ ?_, fun C hC ↦ ?_, fun π ↦ ?_, ?_, ?_⟩
  · simp only [V]
    split_ifs <;> constructor <;> linarith
  · fin_cases π <;> simp [V, ρt, expectation]
  · have htv : tvDist (ρt t) (ρt 0) = t := by
      simp [ρt, tvDist, Fin.sum_univ_two, abs_of_nonneg ht0]
      ring
    refine ⟨htv, ?_⟩
    rw [htv]
    simp [V, ρt, expectation]
    ring
  · have hC0 : C ≠ 0 := by positivity
    refine ⟨fun θ ↦ ?_, ?_, fun hC2 π ↦ ?_⟩
    · fin_cases θ
      · simp [ρ₀, ρC, hC0]
      · change (0 : ℝ) ≤ C * (1 - 1 / C)
        rw [mul_sub, mul_one, mul_one_div_cancel hC0]
        linarith
    · simp [V, ρ₀, ρC, expectation, Fin.sum_univ_two]
      field_simp
    · have h1 : 1 / C ≤ 1 - 1 / C := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < C)]
        rw [sub_mul, one_div_mul_cancel hC0]
        linarith
      fin_cases π
      · simpa [V, ρC, expectation] using mul_le_mul_of_nonneg_right h1 hH
      · simp [V, ρC, expectation]
  · fin_cases π <;> simp [V, ρ₀, expectation, hH]
  · simp [V, ρ₀, expectation, Fin.sum_univ_two]
  · simp [V]

end MathlibExt.Probability.Decision.PlanningForTheWrongPrior
