/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.NoisyCheapTalk
public import Domains.Economics.Delegation.DelegationSetsAndBiases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Talk or delegate: the uniform–quadratic case

A receiver must take a decision whose best value is the state $\theta$, uniform on $[0, 1]$; an
expert who knows $\theta$ prefers the decision $\theta + b$, and both lose the square of the
distance to their preferred decision. The receiver can ask the expert for advice (the
Crawford–Sobel model without noise of `Domains.Economics.NoisyCheapTalk`) or let the expert choose
the decision in a set. For $0 < b < 1/(2\sqrt 3)$, letting the expert choose freely gives the
receiver $-b^2$, strictly more than every equilibrium of advice. For $0 < b < 1/2$, letting the
expert choose in $[0, 1 - b]$ gives the receiver $-(b^2 - 4b^3/3)$, strictly more than every
equilibrium of advice.

The expert's response to a delegation set and the receiver's payoff are `delegationResponse` and
`delegationPayoff` of `Domains.Economics.Delegation.DelegationSetsAndBiases`, for the uniform prior,
the receiver's ideal decision $\theta$, the expert's utility $-t^2$ at the distance $t$ and the
expert's preferred decision $\theta + b$.

* `delegationPayoff_univ`: for every bias $b$, every response of the expert to the whole line gives
  the receiver $-b^2$ and the expert $0$.
* `delegationPayoff_cap`: for $0 < b < 1/2$, every response of the expert to $[0, 1 - b]$ gives the
  receiver $-(b^2 - 4b^3/3)$.
* `delegate_beats_talk`: for $0 < b < 1/(2\sqrt 3)$, full delegation gives the receiver $-b^2$,
  while every equilibrium of advice gives the receiver less than $-b^2$ and the expert less than
  $-2b^2$.
* `cap_beats_talk`: for $0 < b < 1/2$, delegation with the cap $1 - b$ gives the receiver
  $-(b^2 - 4b^3/3)$, more than every equilibrium of advice.

**Reading.** For $0 < b < 1/(2\sqrt 3)$ the receiver loses less by giving the decision away than in
any equilibrium of advice. Under the cap $1 - b$ the decision is $\min(\theta + b, 1 - b)$, and for
$0 < b < 1/2$ it gives the receiver more than every equilibrium of advice: at $b = 2/5$ full
delegation gives $-4/25$, below the only equilibrium payoff $-1/12$, while the cap gives $-28/375$
(tests).

## References

* V. P. Crawford and J. Sobel, *Strategic information transmission*, Econometrica 50 (1982).
* W. Dessein, *Authority and communication in organizations*, Review of Economic Studies 69 (2002).
* M. Goltsman, J. Hörner, G. Pavlov and F. Squintani, *Mediation, arbitration and negotiation*,
  Journal of Economic Theory 144 (2009).
* B. Holmström, *On the theory of delegation*, in M. Boyer and R. Kihlstrom (eds.), *Bayesian Models
  in Economic Theory*, North-Holland (1984).
* N. Melumad and T. Shibano, *Communication in settings with no transfers*, RAND Journal of
  Economics 22 (1991).
-/

@[expose] public section

namespace Domains.Economics.TalkOrDelegate

open MeasureTheory ProbabilityTheory Set Domains.Economics.NoisyCheapTalk _root_.Economics

/-! ### The expert's choice -/

-- With quadratic utility and preferred decision `b + θ`, a decision maximizing the expert's
-- utility over the whole line is `b + θ`.
private theorem eq_of_isMaxOn_univ {b θ y : ℝ}
    (hy : IsMaxOn (fun y => agentUtility (fun t _ => -t ^ 2) b 1 y θ) univ y) : y = b + θ := by
  have h := isMaxOn_iff.1 hy (b + θ) (mem_univ _)
  simp only [agentUtility, agentPreferredDecision, one_mul, sub_self] at h
  nlinarith [sq_nonneg (y - (b + θ))]

-- Over `[0, 1 - b]`, for `0 < b < 1/2` and `θ ≥ 0`, it is `min (b + θ) (1 - b)`.
private theorem eq_of_isMaxOn_Icc {b θ y : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) (hθ : 0 ≤ θ)
    (hyD : y ∈ Icc 0 (1 - b))
    (hy : IsMaxOn (fun y => agentUtility (fun t _ => -t ^ 2) b 1 y θ) (Icc 0 (1 - b)) y) :
    y = min (b + θ) (1 - b) := by
  have hc : min (b + θ) (1 - b) ∈ Icc 0 (1 - b) :=
    ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩
  have h := isMaxOn_iff.1 hy _ hc
  simp only [agentUtility, agentPreferredDecision, one_mul] at h
  rcases le_total (b + θ) (1 - b) with hle | hle
  · rw [min_eq_left hle] at h ⊢
    nlinarith [sq_nonneg (y - (b + θ))]
  · rw [min_eq_right hle] at h ⊢
    nlinarith [hyD.2]

/-! ### Payoffs of delegation -/

-- The receiver's payoff only depends on the decisions at states in `[0, 1]`.
private theorem delegationPayoff_congr {g g' : ℝ → ℝ} (h : EqOn g g' (Icc 0 1)) :
    delegationPayoff unif id g = delegationPayoff unif id g' := by
  unfold delegationPayoff unif
  exact setIntegral_congr_fun measurableSet_Icc fun θ hθ => by simp [principalUtility, h hθ]

/-- **For every bias $b$, letting the expert choose freely gives the receiver $-b^2$ and the expert
$0$.** The state $\theta$ is uniform on $[0, 1]$; the receiver's loss at the decision $d$ is
$(d - \theta)^2$ and the expert's $(d - \theta - b)^2$. For every bias $b$, every response of the
expert to the whole line as delegation set gives the receiver the payoff $-b^2$ and the expert the
payoff $0$: the expert takes $\theta + b$ at every state in $[0, 1]$.

Source: in substance W. Dessein, *Authority and communication in organizations*, Review of Economic
Studies 69 (2002). Derived here: the proof. -/
theorem delegationPayoff_univ {b : ℝ} {g : ℝ → ℝ}
    (hg : delegationResponse unif id (fun t _ => -t ^ 2) b 1 univ g) :
    delegationPayoff unif id g = -b ^ 2 ∧
      ∫ θ, agentUtility (fun t _ => -t ^ 2) b 1 (g θ) θ ∂unif = 0 := by
  have hg' : EqOn g (fun θ => b + θ) (Icc 0 1) := fun θ hθ =>
    eq_of_isMaxOn_univ (hg.2.2 θ hθ).2
  refine ⟨?_, ?_⟩
  · rw [delegationPayoff_congr hg']
    unfold delegationPayoff unif
    simp [principalUtility]
  · unfold unif
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Icc fun θ hθ => by
      simp [agentUtility, agentPreferredDecision, hg' hθ]]
    simp

-- The receiver's loss with the cap `1 - b`: `b²` below `1 - 2b`, `(1 - b - θ)²` above.
private theorem integral_cap {b : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) :
    ∫ θ in Icc (0 : ℝ) 1, -(min (b + θ) (1 - b) - θ) ^ 2 = -(b ^ 2 - 4 * b ^ 3 / 3) := by
  have hcont : Continuous fun θ : ℝ => -(min (b + θ) (1 - b) - θ) ^ 2 := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 - 2 * b)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 : ∫ θ in (0 : ℝ)..(1 - 2 * b), -(min (b + θ) (1 - b) - θ) ^ 2 =
      ∫ θ in (0 : ℝ)..(1 - 2 * b), -b ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith)] at hθ
    rw [min_eq_left (by linarith [hθ.2])]
    ring
  have h2 : ∫ θ in (1 - 2 * b)..1, -(min (b + θ) (1 - b) - θ) ^ 2 =
      ∫ θ in (1 - 2 * b)..1, -(θ - (1 - b)) ^ 2 := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le (by linarith)] at hθ
    rw [min_eq_right (by linarith [hθ.1])]
    ring
  rw [h1, h2, intervalIntegral.integral_const, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]
  simp only [smul_eq_mul]
  ring

/-- **For $0 < b < 1/2$, letting the expert choose in $[0, 1 - b]$ gives the receiver
$-(b^2 - 4b^3/3)$.** The state $\theta$ is uniform on $[0, 1]$; the receiver's loss at the decision
$d$ is $(d - \theta)^2$ and the expert's $(d - \theta - b)^2$. For $0 < b < 1/2$, every response of
the expert to the delegation set $[0, 1 - b]$ gives the receiver the payoff $-(b^2 - 4b^3/3)$: the
expert takes $\min(\theta + b, 1 - b)$ at every state in $[0, 1]$.

Source: in substance, this cap and its value are in M. Goltsman, J. Hörner, G. Pavlov and
F. Squintani, *Mediation, arbitration and negotiation*, Journal of Economic Theory 144 (2009).
Related, on delegation with a cap: B. Holmström, *On the theory of delegation*, in M. Boyer and
R. Kihlstrom (eds.), *Bayesian Models in Economic Theory*, North-Holland (1984), and N. Melumad and
T. Shibano, *Communication in settings with no transfers*, RAND Journal of Economics 22 (1991).
Written here for every response of the expert, with its proof. -/
theorem delegationPayoff_cap {b : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) {g : ℝ → ℝ}
    (hg : delegationResponse unif id (fun t _ => -t ^ 2) b 1 (Icc 0 (1 - b)) g) :
    delegationPayoff unif id g = -(b ^ 2 - 4 * b ^ 3 / 3) := by
  have hg' : EqOn g (fun θ => min (b + θ) (1 - b)) (Icc 0 1) := fun θ hθ =>
    eq_of_isMaxOn_Icc hb hb2 hθ.1 (hg.2.2 θ hθ).1 (hg.2.2 θ hθ).2
  rw [delegationPayoff_congr hg']
  unfold delegationPayoff unif
  simp only [principalUtility, id]
  exact integral_cap hb hb2

/-! ### Comparison with cheap talk -/

/-- **For $0 < b < 1/(2\sqrt 3)$, letting the expert choose freely gives the receiver and the expert
strictly more than every equilibrium of advice.** The state $\theta$ is uniform on $[0, 1]$; the
receiver's loss at the decision $d$ is $(d - \theta)^2$ and the expert's $(d - \theta - b)^2$. For
$0 < b < 1/(2\sqrt 3)$, every response of the expert to the whole line gives the receiver $-b^2$ and
the expert $0$, while every equilibrium of the Crawford–Sobel model without noise gives the receiver
strictly less than $-b^2$ and the expert strictly less than $-2b^2$.

Source: in substance W. Dessein, *Authority and communication in organizations*, Review of Economic
Studies 69 (2002). Derived here: the proof. -/
theorem delegate_beats_talk {b : ℝ} (hb : 0 < b) (hb' : b < 1 / (2 * Real.sqrt 3)) :
    (∀ g, delegationResponse unif id (fun t _ => -t ^ 2) b 1 univ g →
      delegationPayoff unif id g = -b ^ 2 ∧
        ∫ θ, agentUtility (fun t _ => -t ^ 2) b 1 (g θ) θ ∂unif = 0) ∧
    ∀ σ ρ, IsEquilibrium b 0 σ ρ → payoffR 0 σ ρ < -b ^ 2 ∧ payoffS b 0 σ ρ < -2 * b ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := by positivity
  have hb12 : b ^ 2 < 1 / 12 := by
    have : b * (2 * Real.sqrt 3) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hb'
    nlinarith
  refine ⟨fun g hg => delegationPayoff_univ hg, fun σ ρ h => ?_⟩
  obtain ⟨K, hK, -, hpay⟩ := cs_payoff hb h
  have hR : payoffR 0 σ ρ < -b ^ 2 := by
    rw [hpay]
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    rcases eq_or_lt_of_le hK' with h1 | h1
    · rw [← h1]; norm_num; linarith
    · have hK2 : (2 : ℝ) ≤ K := by
        have : 2 ≤ K := by exact_mod_cast h1
        exact_mod_cast this
      have hpos : 0 < 1 / (12 * (K : ℝ) ^ 2) := by positivity
      have hK3 : (3 : ℝ) ≤ (K : ℝ) ^ 2 - 1 := by nlinarith
      have : b ^ 2 ≤ b ^ 2 * ((K : ℝ) ^ 2 - 1) / 3 := by
        have := mul_le_mul_of_nonneg_left hK3 (sq_nonneg b); linarith
      have : -1 / (12 * (K : ℝ) ^ 2) = -(1 / (12 * (K : ℝ) ^ 2)) := by ring
      linarith
  have hS := (noisyTalk_paretoSuperior hb).1 0 ⟨le_rfl, zero_lt_one⟩ σ ρ h
  exact ⟨hR, by rw [hS]; linarith⟩

/-- **For $0 < b < 1/2$, delegating with the cap $1 - b$ gives the receiver strictly more than every
equilibrium of advice.** The state $\theta$ is uniform on $[0, 1]$; the receiver's loss at the
decision $d$ is $(d - \theta)^2$ and the expert's $(d - \theta - b)^2$. For $0 < b < 1/2$, every
response of the expert to the delegation set $[0, 1 - b]$ gives the receiver $-(b^2 - 4b^3/3)$,
strictly more than the receiver's payoff in every equilibrium of the Crawford–Sobel model without
noise.

Source: in substance, the value of the cap and its comparison with advice are in M. Goltsman,
J. Hörner, G. Pavlov and F. Squintani, *Mediation, arbitration and negotiation*, Journal of Economic
Theory 144 (2009). Related: the comparison of full delegation with advice in W. Dessein, *Authority
and communication in organizations*, Review of Economic Studies 69 (2002). Derived here: the
proof. -/
theorem cap_beats_talk {b : ℝ} (hb : 0 < b) (hb2 : b < 1 / 2) :
    (∀ g, delegationResponse unif id (fun t _ => -t ^ 2) b 1 (Icc 0 (1 - b)) g →
      delegationPayoff unif id g = -(b ^ 2 - 4 * b ^ 3 / 3)) ∧
    ∀ σ ρ, IsEquilibrium b 0 σ ρ → payoffR 0 σ ρ < -(b ^ 2 - 4 * b ^ 3 / 3) := by
  refine ⟨fun g hg => delegationPayoff_cap hb hb2 hg, fun σ ρ h => ?_⟩
  obtain ⟨K, hK, -, hpay⟩ := cs_payoff hb h
  rw [hpay]
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rcases eq_or_lt_of_le hK' with h1 | h1
  · -- babbling: `1/12 - (b² - 4b³/3) = (1 - 2b)²(1 + 4b)/12 > 0`
    rw [← h1]
    have : 0 < (1 - 2 * b) ^ 2 * (1 + 4 * b) := by
      have : 0 < (1 - 2 * b) ^ 2 := by nlinarith
      positivity
    nlinarith
  · have hK2 : (2 : ℝ) ≤ K := by
      have : 2 ≤ K := by exact_mod_cast h1
      exact_mod_cast this
    have hpos : 0 < 1 / (12 * (K : ℝ) ^ 2) := by positivity
    have hK3 : (3 : ℝ) ≤ (K : ℝ) ^ 2 - 1 := by nlinarith
    have : b ^ 2 ≤ b ^ 2 * ((K : ℝ) ^ 2 - 1) / 3 := by
      have := mul_le_mul_of_nonneg_left hK3 (sq_nonneg b); linarith
    have : -1 / (12 * (K : ℝ) ^ 2) = -(1 / (12 * (K : ℝ) ^ 2)) := by ring
    have : 0 < 4 * b ^ 3 / 3 := by positivity
    linarith

end Domains.Economics.TalkOrDelegate
