/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.SoftPolicyImprovement
public import CSLibExt.Algorithms.Lean.MDP.SoftBellman

import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# KL-regularized natural policy gradient: improvement at every step and a linear rate

For a finite Markov decision process, $0 \le \gamma < 1$, $\tau > 0$, a reference policy
$\pi_{\mathrm{ref}}$, a constant step $0 < \eta \le (1 - \gamma)/\tau$ and exact evaluation, the
natural policy gradient for softmax policies on the KL-regularized objective improves the policy at
every step and, from a start with $\xi_0 \le Q^{\pi_0}_\tau$, converges at the rate $1 - \eta\tau$.
The regularized value $V^\pi_\tau$ of a policy that charges only actions charged by the reference is
its value when the reward at $s$ is lowered by $\tau$ times the divergence
$\sum_a \pi(a \mid s) \log(\pi(a \mid s)/\pi_{\mathrm{ref}}(a \mid s))$, and
$Q^\pi_\tau = r + \gamma P V^\pi_\tau$. Logits $\xi$ on the pairs of a state and an action give
$\pi_\xi(a \mid s) \propto \pi_{\mathrm{ref}}(a \mid s) e^{\xi(s, a)/\tau}$, and the run is

$$\xi_{t+1} = \xi_t + \frac{\eta\tau}{1 - \gamma}(Q^{\pi_t}_\tau - \xi_t), \ \pi_t = \pi_{\xi_t}.$$

Without the penalty, `CSLibExt.Algorithms.Lean.MDP.NaturalPolicyGradient` gives a rate in $1/T$.

* `tiltPolicy`, `klNpgLogits`, `klNpgPolicy`: the policies $\pi_\xi$, the logits $\xi_t$, $\pi_t$.
* `tiltPolicy_shift`: shifts of the logits by functions of the state, and the start condition.
* `klNpgPolicy_succ`: a step multiplies $\pi_t^\alpha \pi_{\mathrm{ref}}^{1 - \alpha}$ by
  $e^{\eta Q^{\pi_t}_\tau/(1 - \gamma)}$, with $\alpha = 1 - \eta\tau/(1 - \gamma)$.
* `klNpg_improvement`, `klNpg_linear_rate`: improvement, and the rate $1 - \eta\tau$.
* `klNpg_soft_policy_iteration`: at the largest step, soft policy iteration, with the rate $\gamma$.

## References

* S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, *Fast global convergence of natural policy
  gradient methods with entropy regularization*, Operations Research 70 (2022).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RegularizedNaturalPolicyGradient

open Simplex Simplex.StochasticPolicy Cslib.MachineLearning.KLRegularizedReward MeasureTheory
  InformationTheory

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {M : MDP S A ℝ} {γ : ℝ}

/-- **Policy of logits.** For a reference policy $\pi_{\mathrm{ref}}$, a real $\tau$ and logits
$\xi$ on the pairs of a state and an action, the policy with
$\pi_\xi(a \mid s) \propto \pi_{\mathrm{ref}}(a \mid s)\, e^{\xi(s, a)/\tau}$ at each state $s$.

Source: introduced here, as notation. -/
noncomputable def tiltPolicy (πref : S → PMF A) (τ : ℝ) (ξ : S × A → ℝ) : StochasticPolicy S A :=
  fun s =>
  { weights := Finsupp.equivFunOnFinite.symm fun a => (optimalPolicy ξ πref τ s a).toReal
    nonneg := fun a => by simp
    total := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simpa using MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _ }

/-- **Logits of the regularized natural policy gradient.** For a finite MDP with stochastic
transitions, $0 \le \gamma < 1$, a reference policy, reals $\tau$, $\eta$ and start logits
$\xi_0$: $\xi_{t+1} = \xi_t + \eta\tau(Q^{\pi_t}_\tau - \xi_t)/(1 - \gamma)$, with $\pi_t$ the
policy of $\xi_t$.

Source: S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, *Fast global convergence of natural policy
gradient methods with entropy regularization*, Operations Research 70 (2022), in substance, for a
uniform reference. -/
noncomputable def klNpgLogits (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (πref : S → PMF A) (τ η : ℝ) (ξ₀ : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => ξ₀
  | t + 1 => fun p => klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ t p + η * τ / (1 - γ) *
      (qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ
        (tiltPolicy πref τ (klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ t))) p.1 p.2 -
        klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ t p)

/-- **Policies of the regularized natural policy gradient.** The policy $\pi_t$ of the logits
$\xi_t$ of the run.

Source: introduced here, as notation. -/
noncomputable def klNpgPolicy (M : MDP S A ℝ) (γ : ℝ) (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (πref : S → PMF A) (τ η : ℝ) (ξ₀ : S × A → ℝ) (t : ℕ) : StochasticPolicy S A :=
  tiltPolicy πref τ (klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ t)

variable (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

omit [Fintype S] [DecidableEq S] in
-- The probabilities of the tilted policy.
private theorem tiltPolicy_prob (πref : S → PMF A) (τ : ℝ) (ξ : S × A → ℝ) (s : S) (a : A) :
    (tiltPolicy πref τ ξ).prob s a = (optimalPolicy ξ πref τ s a).toReal := by
  simp [tiltPolicy, StochasticPolicy.prob]

omit [Fintype S] [DecidableEq S] in
-- The tilted policy charges only the actions that the reference charges.
private theorem tiltPolicy_supp (πref : S → PMF A) (τ : ℝ) (ξ : S × A → ℝ) (s : S) (a : A)
    (h : πref s a = 0) : (tiltPolicy πref τ ξ).prob s a = 0 := by
  rw [tiltPolicy_prob, (optimalPolicy_eq_zero_iff _ _ _ _ _).2 h, ENNReal.toReal_zero]

omit [Fintype S] [DecidableEq S] in
-- Gibbs' inequality at a state: for a policy that charges only actions charged by the reference,
-- `∑ σ ξ - τ ∑ σ log (σ / π_ref) ≤ τ log Z(ξ)`.
private theorem gibbs (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) (ξ : S × A → ℝ) (s : S)
    (σ : StochasticPolicy S A) (hσ : ∀ a, πref s a = 0 → σ.prob s a = 0) :
    ∑ a, σ.prob s a * ξ (s, a) -
        τ * ∑ a, σ.prob s a * Real.log (σ.prob s a / (πref s a).toReal) ≤
      τ * Real.log (partitionFunction ξ πref τ s) := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let δ : PMF A := PMF.ofFintype (fun a => ENNReal.ofReal (σ.prob s a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => σ.prob_nonneg s a, σ.sum_prob,
      ENNReal.ofReal_one])
  have hδ : ∀ a, (δ a).toReal = σ.prob s a := fun a => by
    simp only [δ, PMF.ofFintype_apply, ENNReal.toReal_ofReal (σ.prob_nonneg s a)]
  have h := sub_eq_log_partitionFunction_sub_klDiv ξ πref hτ.ne' s (δ := δ) fun a ha => by
    simp only [δ, PMF.ofFintype_apply, hσ a ha, ENNReal.ofReal_zero]
  simp only [hδ] at h
  rw [h]
  have := mul_nonneg hτ.le
    (ENNReal.toReal_nonneg (a := klDiv δ.toMeasure (optimalPolicy ξ πref τ s).toMeasure))
  linarith

omit [Fintype S] [DecidableEq S] in
-- Equality in Gibbs' inequality for the tilted policy.
private theorem gibbs_tilt (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) (ξ : S × A → ℝ) (s : S) :
    ∑ a, (tiltPolicy πref τ ξ).prob s a * ξ (s, a) - τ * ∑ a, (tiltPolicy πref τ ξ).prob s a *
        Real.log ((tiltPolicy πref τ ξ).prob s a / (πref s a).toReal) =
      τ * Real.log (partitionFunction ξ πref τ s) := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have h := sub_eq_log_partitionFunction_sub_klDiv ξ πref hτ.ne' s
    (δ := optimalPolicy ξ πref τ s) fun a ha => (optimalPolicy_eq_zero_iff ξ πref τ s a).2 ha
  simpa only [klDiv_self, ENNReal.toReal_zero, mul_zero, sub_zero, ← tiltPolicy_prob] using h

omit [DecidableEq S] in
-- The Bellman update of a policy against `V`, through the action values `Q_V`.
private theorem update_eq (πref : S → PMF A) (τ : ℝ) (σ : StochasticPolicy S A) (V : S → ℝ)
    (s : S) : (policyReward M σ s -
      τ * ∑ a, σ.prob s a * Real.log (σ.prob s a / (πref s a).toReal)) +
      γ * ∑ s', policyKernel M σ s s' * V s' = ∑ a, σ.prob s a * qValue M γ V s a -
        τ * ∑ a, σ.prob s a * Real.log (σ.prob s a / (πref s a).toReal) := by
  rw [sum_prob_mul_qValue]; ring

-- The Bellman equation of the regularized value, through the action values.
private theorem value_eq (πref : S → PMF A) (τ : ℝ) (σ : StochasticPolicy S A) (s : S) :
    klRegularizedValue M γ hM hγ0 hγ1 πref τ σ s =
      ∑ a, σ.prob s a * qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ σ) s a -
        τ * ∑ a, σ.prob s a * Real.log (σ.prob s a / (πref s a).toReal) := by
  rw [← update_eq]
  exact mrpValue_eq (policyKernel_mem hM σ) hγ0 hγ1 _ s

-- The regularized value of a policy that charges only actions of the reference is at most the
-- soft optimal value.
private theorem value_le (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) (σ : StochasticPolicy S A)
    (hσ : ∀ s a, πref s a = 0 → σ.prob s a = 0) :
    klRegularizedValue M γ hM hγ0 hγ1 πref τ σ ≤ softOptimalValue M γ τ πref hM hγ0 hγ1 hτ := by
  have hfix := (softOptimalValue_spec (πref := πref) hM hγ0 hγ1 hτ).1
  refine mrpValue_le (policyKernel_mem hM σ) hγ0 hγ1 fun s => ?_
  rw [← congrFun hfix s, update_eq]
  exact gibbs πref hτ (qReward M γ (softOptimalValue M γ τ πref hM hγ0 hγ1 hτ)) s σ (hσ s)

-- For a tilted policy whose logits are at most its action values, `τ log Z(ξ) ≤ V`.
private theorem logZ_le_value (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) (ξ : S × A → ℝ)
    (hξ : ∀ s a, ξ (s, a) ≤
      qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ)) s a) (s : S) :
    τ * Real.log (partitionFunction ξ πref τ s) ≤
      klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ) s := by
  rw [value_eq, ← gibbs_tilt πref hτ ξ s]
  have : ∑ a, (tiltPolicy πref τ ξ).prob s a * ξ (s, a) ≤ ∑ a, (tiltPolicy πref τ ξ).prob s a *
      qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ)) s a :=
    Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hξ s a) (prob_nonneg _ s a)
  linarith

omit [Fintype S] [DecidableEq S] in
-- If `ξ ≤ ξ' + c` at the state `s`, then `τ log Z(ξ) ≤ τ log Z(ξ') + c`.
private theorem logZ_le_add (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) {ξ ξ' : S × A → ℝ} (s : S)
    {c : ℝ} (h : ∀ a, ξ (s, a) ≤ ξ' (s, a) + c) :
    τ * Real.log (partitionFunction ξ πref τ s) ≤
      τ * Real.log (partitionFunction ξ' πref τ s) + c := by
  have h1 := gibbs πref hτ ξ' s _ (tiltPolicy_supp πref τ ξ s)
  have h2 : ∑ a, (tiltPolicy πref τ ξ).prob s a * ξ (s, a) ≤
      ∑ a, (tiltPolicy πref τ ξ).prob s a * ξ' (s, a) + c := by
    calc _ ≤ ∑ a, (tiltPolicy πref τ ξ).prob s a * (ξ' (s, a) + c) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (prob_nonneg _ s a)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]
  linarith [gibbs_tilt πref hτ ξ s]

-- One step that moves the logits towards the action values by a weight `0 < w ≤ 1` does not
-- lower the regularized value.
private theorem improve (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) {w : ℝ} (hw0 : 0 < w)
    (hw1 : w ≤ 1) (ξ : S × A → ℝ) :
    klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ) ≤
      klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ (fun p => ξ p + w *
        (qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ)) p.1 p.2 -
          ξ p))) := by
  set V := klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ) with hV
  set ξ' : S × A → ℝ := fun p => ξ p + w * (qValue M γ V p.1 p.2 - ξ p) with hξ'
  refine le_mrpValue (policyKernel_mem hM (tiltPolicy πref τ ξ')) hγ0 hγ1 fun s => ?_
  rw [update_eq]
  have e1 := gibbs_tilt πref hτ ξ' s
  have i1 := gibbs πref hτ ξ s _ (tiltPolicy_supp πref τ ξ' s)
  have i2 := gibbs πref hτ ξ' s _ (tiltPolicy_supp πref τ ξ s)
  have e2 := gibbs_tilt πref hτ ξ s
  have hv := value_eq hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ) s
  rw [← hV] at hv
  have x : ∀ σ : StochasticPolicy S A, ∑ a, σ.prob s a * ξ' (s, a) =
      (1 - w) * ∑ a, σ.prob s a * ξ (s, a) + w * ∑ a, σ.prob s a * qValue M γ V s a := fun σ => by
    simp only [hξ', Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [x] at e1 i2
  have h1 := mul_le_mul_of_nonneg_left i1 (sub_nonneg.2 hw1)
  by_contra hlt
  nlinarith [mul_pos hw0 (sub_pos.2 (not_le.1 hlt))]

omit [Fintype S] [DecidableEq S] in
-- The logarithm of a probability of the tilted policy, at an action charged by the reference.
private theorem log_tiltPolicy (πref : S → PMF A) (τ : ℝ) (ξ : S × A → ℝ) (s : S) (a : A)
    (h : πref s a ≠ 0) :
    Real.log ((tiltPolicy πref τ ξ).prob s a) = Real.log (πref s a).toReal + ξ (s, a) / τ -
      Real.log (partitionFunction ξ πref τ s) := by
  have hp : 0 < (πref s a).toReal := ENNReal.toReal_pos h (PMF.apply_ne_top _ _)
  rw [tiltPolicy_prob, optimalPolicy_toReal, Real.log_div (mul_pos hp (Real.exp_pos _)).ne'
    (partitionFunction_pos _ _ _ _).ne', Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- **For a finite MDP and $0 \le \gamma < 1$, a shift of the logits by a function of the state
keeps their policy, and some shift gives the start condition.** For stochastic transitions, a
reference policy and a real $\tau$: $\pi_\xi(a \mid s) = 0$ where
$\pi_{\mathrm{ref}}(a \mid s) = 0$; the logits $\xi(s, a) + c(s)$ have the policy of $\xi$ for
every $c$; and some $c$ gives $\xi(s, a) + c(s) \le Q^{\pi_\xi}_\tau(s, a)$ at every pair.

Source: derived here. -/
theorem tiltPolicy_shift (πref : S → PMF A) (τ : ℝ) (ξ : S × A → ℝ) :
    (∀ s a, πref s a = 0 → (tiltPolicy πref τ ξ).prob s a = 0) ∧
    (∀ c : S → ℝ, tiltPolicy πref τ (fun p => ξ p + c p.1) = tiltPolicy πref τ ξ) ∧
    ∃ c : S → ℝ, ∀ s a, ξ (s, a) + c s ≤
      qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ)) s a := by
  refine ⟨tiltPolicy_supp πref τ ξ, fun c => ?_, ?_⟩
  · have h := optimalPolicy_eq_of_rewardSetoid (r := fun p => ξ p + c p.1) (r' := ξ)
      (Cslib.MachineLearning.rewardSetoid_apply.2 ⟨c, fun x y => by ring⟩) πref τ
    funext s
    ext a
    change (tiltPolicy πref τ _).prob s a = (tiltPolicy πref τ ξ).prob s a
    rw [tiltPolicy_prob, tiltPolicy_prob, h]
  · set Q := qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ))
    refine ⟨fun s => -∑ b, |ξ (s, b) - Q s b|, fun s a => ?_⟩
    have h1 := Finset.single_le_sum (f := fun b => |ξ (s, b) - Q s b|)
      (fun b _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := le_abs_self (ξ (s, a) - Q s a)
    linarith

/-- **For a finite MDP, $0 \le \gamma < 1$ and $\tau > 0$, a step of the regularized natural
policy gradient multiplies the policy.** For stochastic transitions, a reference policy, a real
$\eta$ and $\alpha = 1 - \eta\tau/(1 - \gamma)$, there are positive normalizers $Z(s)$ with

$$\pi_{t+1}(a \mid s) = \pi_t(a \mid s)^\alpha\, \pi_{\mathrm{ref}}(a \mid s)^{1 - \alpha}\,
e^{\eta Q^{\pi_t}_\tau(s, a)/(1 - \gamma)} / Z(s).$$

Powers are real powers, with $0^0 = 1$ and $0^x = 0$ for $x \ne 0$. At the largest step
$\alpha = 0$, the factor $\pi_t(a \mid s)^0$ is $1$ even where $\pi_t(a \mid s) = 0$, so the step
gives $\pi_{\mathrm{ref}}(a \mid s)\, e^{\eta Q^{\pi_t}_\tau(s, a)/(1 - \gamma)} / Z(s)$ at every
pair.

Source: S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, *Fast global convergence of natural policy
gradient methods with entropy regularization*, Operations Research 70 (2022), in substance, for a
uniform reference. -/
theorem klNpgPolicy_succ (πref : S → PMF A) {τ : ℝ} (hτ : 0 < τ) (η : ℝ) (ξ₀ : S × A → ℝ) (t : ℕ) :
    ∃ Z : S → ℝ, (∀ s, 0 < Z s) ∧ ∀ s a,
      (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ (t + 1)).prob s a =
        (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t).prob s a ^ (1 - η * τ / (1 - γ)) *
          (πref s a).toReal ^ (η * τ / (1 - γ)) * Real.exp (η * qValue M γ
            (klRegularizedValue M γ hM hγ0 hγ1 πref τ (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t))
              s a / (1 - γ)) / Z s := by
  set ξ := klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ t with hξ
  set w := η * τ / (1 - γ) with hw
  have h1γ : 1 - γ ≠ 0 := by linarith
  refine ⟨fun s => partitionFunction (klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ (t + 1)) πref τ s /
      partitionFunction ξ πref τ s ^ (1 - w), fun s => div_pos (partitionFunction_pos _ _ _ _)
      (Real.rpow_pos_of_pos (partitionFunction_pos _ _ _ _) _), fun s a => ?_⟩
  have hp : 0 ≤ (πref s a).toReal := ENNReal.toReal_nonneg
  have hZt := partitionFunction_pos ξ πref τ s
  have hZ1 := partitionFunction_pos (klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ (t + 1)) πref τ s
  have hpow : (πref s a).toReal ^ (1 - w) * (πref s a).toReal ^ w = (πref s a).toReal := by
    rw [← Real.rpow_add' hp (by simp), sub_add_cancel, Real.rpow_one]
  simp only [klNpgPolicy, tiltPolicy_prob, optimalPolicy_toReal]
  rw [← hξ]
  set Q := qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ)) s a
  rw [show klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ (t + 1) (s, a) = ξ (s, a) + w * (Q - ξ (s, a))
      from rfl, show Real.exp ((ξ (s, a) + w * (Q - ξ (s, a))) / τ) =
      Real.exp (ξ (s, a) / τ) ^ (1 - w) * Real.exp (η * Q / (1 - γ)) by
    rw [← Real.exp_mul, ← Real.exp_add, hw]; congr 1; field_simp; ring,
    Real.div_rpow (mul_nonneg hp (Real.exp_pos _).le) hZt.le, Real.mul_rpow hp (Real.exp_pos _).le]
  conv_lhs => rw [← hpow]
  field_simp

/-- **For a finite MDP, $0 \le \gamma < 1$, $\tau > 0$, a constant step
$0 < \eta \le (1 - \gamma)/\tau$ and exact evaluation, the regularized natural policy gradient
improves the policy.** For stochastic transitions, any reference policy, any start logits and
every $t$: $V^{\pi_t}_\tau \le V^{\pi_{t+1}}_\tau$ at every state, and
$Q^{\pi_t}_\tau \le Q^{\pi_{t+1}}_\tau$ at every pair.

Source: S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, *Fast global convergence of natural policy
gradient methods with entropy regularization*, Operations Research 70 (2022), in substance. -/
theorem klNpg_improvement (πref : S → PMF A) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hητ : η * τ ≤ 1 - γ) (ξ₀ : S × A → ℝ) (t : ℕ) :
    klRegularizedValue M γ hM hγ0 hγ1 πref τ (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t) ≤
        klRegularizedValue M γ hM hγ0 hγ1 πref τ (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ (t + 1)) ∧
      ∀ s a, qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ
          (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t)) s a ≤ qValue M γ (klRegularizedValue M γ hM
            hγ0 hγ1 πref τ (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ (t + 1))) s a := by
  have h := improve hM hγ0 hγ1 πref hτ (div_pos (mul_pos hη hτ) (sub_pos.2 hγ1))
    ((div_le_one (sub_pos.2 hγ1)).2 hητ) (klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ t)
  exact ⟨h, fun s a => qValue_mono hM hγ0 h s a⟩

/-- **For a finite MDP, $0 \le \gamma < 1$, $\tau > 0$, a constant step
$0 < \eta \le (1 - \gamma)/\tau$ and exact evaluation, from a start with
$\xi_0 \le Q^{\pi_0}_\tau$, the regularized natural policy gradient converges at the rate
$1 - \eta\tau$.** For stochastic transitions and a reference policy, let $V^*$ be the soft optimal
value, $Q^* = r + \gamma P V^*$ and $\pi^*$ the policy of the logits $Q^*$. For every $C$ with
$Q^* - \xi_0 \le C$ at every pair and every $t$, with $0^0 = 1$ when $\eta\tau = 1$:

1. $0 \le V^* - V^{\pi_t}_\tau \le (1 - \eta\tau)^t C$ at every state;
2. $0 \le Q^* - Q^{\pi_t}_\tau \le \gamma (1 - \eta\tau)^t C$ at every pair;
3. $|\log \pi^*(a \mid s) - \log \pi_t(a \mid s)| \le (1 - \eta\tau)^t C/\tau$ at every pair
   with $\pi_{\mathrm{ref}}(a \mid s) > 0$.

Source: S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, *Fast global convergence of natural policy
gradient methods with entropy regularization*, Operations Research 70 (2022), in
substance, for a uniform reference and with other constants; derived here: this statement. -/
theorem klNpg_linear_rate (πref : S → PMF A) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η)
    (hητ : η * τ ≤ 1 - γ) (ξ₀ : S × A → ℝ) (hstart : ∀ s a, ξ₀ (s, a) ≤
      qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ₀)) s a)
    {C : ℝ} (hC : ∀ s a, qValue M γ (softOptimalValue M γ τ πref hM hγ0 hγ1 hτ) s a -
      ξ₀ (s, a) ≤ C) (t : ℕ) :
    (∀ s, softOptimalValue M γ τ πref hM hγ0 hγ1 hτ s - klRegularizedValue M γ hM hγ0 hγ1 πref τ
        (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t) s ∈ Set.Icc 0 ((1 - η * τ) ^ t * C)) ∧
    (∀ s a, qValue M γ (softOptimalValue M γ τ πref hM hγ0 hγ1 hτ) s a - qValue M γ
        (klRegularizedValue M γ hM hγ0 hγ1 πref τ (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t)) s a ∈
          Set.Icc 0 (γ * ((1 - η * τ) ^ t * C))) ∧
    ∀ s a, πref s a ≠ 0 → |Real.log ((tiltPolicy πref τ
        (qReward M γ (softOptimalValue M γ τ πref hM hγ0 hγ1 hτ))).prob s a) -
      Real.log ((klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t).prob s a)| ≤
        (1 - η * τ) ^ t * C / τ := by
  set W := softOptimalValue M γ τ πref hM hγ0 hγ1 hτ with hW
  set ξ := klNpgLogits M γ hM hγ0 hγ1 πref τ η ξ₀ with hξ
  set V : ℕ → S → ℝ := fun t =>
    klRegularizedValue M γ hM hγ0 hγ1 πref τ (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t) with hV
  set w := η * τ / (1 - γ) with hw
  have hw0 : 0 ≤ w := (div_pos (mul_pos hη hτ) (sub_pos.2 hγ1)).le
  have hw1 : w ≤ 1 := (div_le_one (sub_pos.2 hγ1)).2 hητ
  have hwγ : w * (1 - γ) = η * τ := by rw [hw]; field_simp
  have hfix : ∀ s, τ * Real.log (partitionFunction (qReward M γ W) πref τ s) = W s :=
    fun s => congrFun (softOptimalValue_spec hM hγ0 hγ1 hτ).1 s
  have hle : ∀ t, V t ≤ W := fun t =>
    value_le hM hγ0 hγ1 πref hτ _ fun s a => tiltPolicy_supp πref τ _ s a
  have hbd : ∀ t c, (∀ s a, ξ t (s, a) ≤ qValue M γ (V t) s a) →
      (∀ s a, qValue M γ W s a - ξ t (s, a) ≤ c) → ∀ s,
        τ * Real.log (partitionFunction (ξ t) πref τ s) ≤ V t s ∧
        W s ≤ τ * Real.log (partitionFunction (ξ t) πref τ s) + c := fun t c h1 h2 s =>
    ⟨logZ_le_value hM hγ0 hγ1 πref hτ (ξ t) h1 s, by
      rw [← hfix s]; exact logZ_le_add πref hτ s fun a => by
        have := h2 s a; simp only [qReward]; linarith⟩
  have inv : ∀ t, (∀ s a, ξ t (s, a) ≤ qValue M γ (V t) s a) ∧
      (∀ s a, qValue M γ W s a - ξ t (s, a) ≤ (1 - η * τ) ^ t * C) := by
    intro t
    induction t with
    | zero => exact ⟨hstart, fun s a => by rw [pow_zero, one_mul]; exact hC s a⟩
    | succ t ih =>
      obtain ⟨h1, h2⟩ := ih
      have hQ := fun s a => le_of_abs_le (abs_qValue_sub_le (M := M) hM hγ0 (V := W) (W := V t)
        (d := (1 - η * τ) ^ t * C) (fun s => abs_le.2 ⟨by linarith [hbd t _ h1 h2 s, hle t s],
          by linarith [hbd t _ h1 h2 s]⟩) s a)
      have himp : ∀ s a, qValue M γ (V t) s a ≤ qValue M γ (V (t + 1)) s a :=
        (klNpg_improvement hM hγ0 hγ1 πref hτ hη hητ ξ₀ t).2
      have e : ∀ s a, ξ (t + 1) (s, a) =
          ξ t (s, a) + w * (qValue M γ (V t) s a - ξ t (s, a)) := fun s a => rfl
      refine ⟨fun s a => ?_, fun s a => ?_⟩
      · have := mul_le_mul_of_nonneg_left (sub_nonneg.2 (h1 s a)) (sub_nonneg.2 hw1)
        linarith [e s a, himp s a]
      · have k1 := mul_le_mul_of_nonneg_left (h2 s a) (sub_nonneg.2 hw1)
        have k2 := mul_le_mul_of_nonneg_left (hQ s a) hw0
        rw [e s a, pow_succ]
        have k3 : (1 - w) * ((1 - η * τ) ^ t * C) + w * (γ * ((1 - η * τ) ^ t * C)) =
            (1 - η * τ) ^ t * C * (1 - η * τ) := by
          linear_combination (-((1 - η * τ) ^ t * C)) * hwγ
        linarith
  obtain ⟨h1, h2⟩ := inv t
  have hb := hbd t _ h1 h2
  refine ⟨fun s => ⟨sub_nonneg.2 (hle t s), by linarith [hb s]⟩, fun s a =>
    ⟨sub_nonneg.2 (qValue_mono hM hγ0 (hle t) s a), le_of_abs_le (abs_qValue_sub_le hM hγ0
      (fun s => abs_le.2 ⟨by linarith [hb s, hle t s], by linarith [hb s]⟩) s a)⟩,
    fun s a hpa => ?_⟩
  have hQW := qValue_mono hM hγ0 (hle t) s a
  rw [show klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t = tiltPolicy πref τ (ξ t) from rfl,
    log_tiltPolicy _ _ _ _ _ hpa, log_tiltPolicy _ _ _ _ _ hpa]
  have hD : Real.log (πref s a).toReal + qReward M γ W (s, a) / τ -
      Real.log (partitionFunction (qReward M γ W) πref τ s) -
      (Real.log (πref s a).toReal + ξ t (s, a) / τ -
        Real.log (partitionFunction (ξ t) πref τ s)) =
      ((qValue M γ W s a - ξ t (s, a)) -
        (W s - τ * Real.log (partitionFunction (ξ t) πref τ s))) / τ := by
    rw [← hfix s]
    simp only [qReward]
    field_simp
    ring
  rw [hD, abs_div, abs_of_pos hτ, div_le_div_iff_of_pos_right hτ, abs_le]
  constructor <;> linarith [hb s, h1 s a, h2 s a, hle t s]

/-- **For a finite MDP, $0 \le \gamma < 1$, $\tau > 0$, the largest step
$\eta = (1 - \gamma)/\tau$ and exact evaluation, the regularized natural policy gradient is soft
policy iteration and, from a start with $\xi_0 \le Q^{\pi_0}_\tau$, converges at the rate
$\gamma$.** For stochastic transitions and a reference policy: $\pi_{t+1}$ is the soft policy
improvement of $\pi_t$, the policy of the logits $Q^{\pi_t}_\tau$; and from a start with
$\xi_0 \le Q^{\pi_0}_\tau$, for every $C$ with $Q^* - \xi_0 \le C$ at every pair,
$V^* - V^{\pi_t}_\tau \le \gamma^t C$ at every state, with $0^0 = 1$.

Source: S. Cen, C. Cheng, Y. Chen, Y. Wei and Y. Chi, *Fast global convergence of natural policy
gradient methods with entropy regularization*, Operations Research 70 (2022), in substance, for a
uniform reference. -/
theorem klNpg_soft_policy_iteration (πref : S → PMF A) {τ η : ℝ} (hτ : 0 < τ) (hητ : η * τ = 1 - γ)
    (ξ₀ : S × A → ℝ) :
    (∀ t, klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ (t + 1) =
      softImprove M γ hM hγ0 hγ1 πref τ (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t)) ∧
    ((∀ s a, ξ₀ (s, a) ≤
        qValue M γ (klRegularizedValue M γ hM hγ0 hγ1 πref τ (tiltPolicy πref τ ξ₀)) s a) →
      ∀ C, (∀ s a, qValue M γ (softOptimalValue M γ τ πref hM hγ0 hγ1 hτ) s a - ξ₀ (s, a) ≤ C) →
        ∀ t s, softOptimalValue M γ τ πref hM hγ0 hγ1 hτ s - klRegularizedValue M γ hM hγ0 hγ1
          πref τ (klNpgPolicy M γ hM hγ0 hγ1 πref τ η ξ₀ t) s ≤ γ ^ t * C) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hw : η * τ / (1 - γ) = 1 := by rw [hητ]; exact div_self h1γ.ne'
  have hη : 0 < η := by nlinarith
  refine ⟨fun t => ?_, fun hstart C hC t s => ?_⟩
  · change tiltPolicy πref τ _ = tiltPolicy πref τ _
    congr 1
    funext p
    change _ + η * τ / (1 - γ) * (_ - _) = _
    rw [hw, one_mul, add_sub_cancel]; rfl
  · have h := ((klNpg_linear_rate hM hγ0 hγ1 πref hτ hη hητ.le ξ₀ hstart hC t).1 s).2
    rwa [show 1 - η * τ = γ by linarith] at h

end Cslib.Algorithms.Lean.MarkovDecision.RegularizedNaturalPolicyGradient
