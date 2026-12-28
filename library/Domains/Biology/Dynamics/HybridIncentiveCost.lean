/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.InstitutionalIncentiveCost
public import Domains.Biology.Ecology.PairwiseComparisonRanking
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Hybrid institutional incentives in finite populations

For a nonnegative incentive, an institution that may either reward each cooperator or punish each
defector, whichever is cheaper for the current number of cooperators, pays the hybrid cost; the
definition extends it to every real incentive by the same formula. For the Fermi birth–death chain
on the number of cooperators of `Domains.Biology.Dynamics.InstitutionalIncentiveCost`, this module
defines the expected total hybrid cost, the long-run frequency of cooperation in the limit of rare
mutation and the incentive threshold for a desired frequency. The fixation probabilities of a single
cooperator and of a single defector are the fixation probabilities
`Domains.Biology.Ecology.PairwiseComparisonRanking.fixation` of the pairwise comparison process with
the Fermi function `Real.sigmoid` and the constant payoff advantage $\delta + \theta$ of a
cooperator, respectively $-(\delta + \theta)$ of a defector: the step weights `upStep` and
`downStep` of that process are the Fermi steps `fermiStep` of the incentive chain.

## Main definitions

* `Domains.Biology.Dynamics.InstitutionalIncentiveCost.hybridCost`: the expected total cost of the
  hybrid incentive.
* `Domains.Biology.Dynamics.InstitutionalIncentiveCost.cooperationFrequency` and
  `Domains.Biology.Dynamics.InstitutionalIncentiveCost.cooperationThreshold`: the long-run
  frequency of cooperation and the incentive threshold for a desired frequency.

## Main results

* `Domains.Biology.Dynamics.InstitutionalIncentiveCost.fixation_div_fixation`: the ratio of the
  fixation probabilities of a single cooperator and a single defector.
* `Domains.Biology.Dynamics.InstitutionalIncentiveCost.le_cooperationFrequency_iff`: the long-run
  frequency of cooperation is at least $\omega$ exactly at or above the threshold.
* `Domains.Biology.Dynamics.InstitutionalIncentiveCost.hybridCost_eq_reward` and
  `Domains.Biology.Dynamics.InstitutionalIncentiveCost.hybridCost_eq_punishment`: when one
  incentive is much more efficient than the other, the hybrid cost is the cost of that incentive
  alone, for every incentive.
* `Domains.Biology.Dynamics.InstitutionalIncentiveCost.hybridCost_zero`: without incentive, the
  hybrid incentive, reward alone and punishment alone cost nothing.

## References

* [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional incentives
  for promoting cooperation in finite populations* (Journal of Mathematical Biology 87 (2023),
  article 77, Section 2 and Proposition 1)][duong2023hybrid]
-/

@[expose] public section

namespace Domains.Biology.Dynamics.InstitutionalIncentiveCost

open Domains.Biology.Ecology.PairwiseComparisonRanking
  (fixation upStep downStep fixation_pos fermi_rank_invariance)

-- Written in the shape of `expectedCost`, with the weight `min (j / a) ((N - j) / b)` in place of
-- `j` or `N - j`.
/-- **Expected total cost of hybrid institutional incentives.** In a population of $N \ge 2$
players with payoff difference $\delta$ between cooperators and defectors, an incentive $\theta$,
selection intensity $\beta$ and efficiency ratios $a, b$, let $(n_{ik})_{i,k=1}^{N-1}$ be the
fundamental matrix `fundamentalMatrix N β δ θ` of the Fermi chain on the transient states
$1, \dots, N-1$ (the number of cooperators). When there are $j$ cooperators, the institution pays
$\theta \min(j/a, (N-j)/b)$; for $\theta \ge 0$ this is the cheaper of paying $\theta/a$ to raise
each cooperator's payoff by $\theta$ and paying $\theta/b$ to lower each defector's payoff by
$\theta$. With a single mutant equally likely to arise in either monomorphic state, the expected
total cost is

$$E_{\mathrm{mix}}(\theta) = \frac{\theta}{2} \sum_{j=1}^{N-1} (n_{1j} + n_{N-1,j})
\min\Big(\frac{j}{a}, \frac{N-j}{b}\Big).$$

The value for $N < 2$ is an auxiliary extension by zero. The definition accepts any real
$\beta$, $\delta$, $\theta$, $a$ and $b$, with $x / 0$ read as $0$; for $\theta < 0$ it is given by
the same formula, in which $\theta \min(j/a, (N-j)/b)$ is the larger of $\theta j/a$ and
$\theta (N-j)/b$.

Source: [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional
incentives for promoting cooperation in finite populations* (Journal of Mathematical Biology 87
(2023), article 77, Section 2, Equation (2))][duong2023hybrid]. -/
noncomputable def hybridCost (N : ℕ) (β δ θ a b : ℝ) : ℝ :=
  if hN : 2 ≤ N then
    let first : Fin (N - 1) := ⟨0, by omega⟩
    let last : Fin (N - 1) := ⟨N - 2, by omega⟩
    let F := fundamentalMatrix N β δ θ
    θ * ∑ i : Fin (N - 1), (F first i + F last i) / 2 *
      min (((i.val : ℝ) + 1) / a) (((N : ℝ) - ((i.val : ℝ) + 1)) / b)
  else 0

-- The up-step weights of the pairwise comparison process with the Fermi function and the
-- constant advantage `δ + θ` are the Fermi steps towards more cooperators.
private theorem fermiStep_true_eq_upStep {N : ℕ} (β δ θ : ℝ) (i : Fin (N - 1)) :
    fermiStep N β δ θ i true = upStep Real.sigmoid β N (fun _ => δ + θ) (i.val + 1) := by
  simp only [fermiStep, upStep, Real.sigmoid_def, ite_true]
  push_cast
  rw [show -β * (δ + θ) = -(β * (δ + θ)) by ring]
  field_simp

-- The down-step weights of the same process are the Fermi steps towards fewer cooperators.
private theorem fermiStep_false_eq_downStep {N : ℕ} (β δ θ : ℝ) (i : Fin (N - 1)) :
    fermiStep N β δ θ i false = downStep Real.sigmoid β N (fun _ => δ + θ) (i.val + 1) := by
  simp only [fermiStep, downStep, Real.sigmoid_def, Bool.false_eq_true, ite_false]
  push_cast
  rw [show β * (δ + θ) = -(-(β * (δ + θ))) by ring]
  field_simp

/-- **Long-run frequency of cooperation.** In a population of $N$ players with payoff difference
$\delta$ between cooperators and defectors, incentive $\theta$ and selection intensity $\beta$,
let $\rho_{D,C}$ and $\rho_{C,D}$ be the fixation probabilities of a single cooperator among
defectors and of a single defector among cooperators: the fixation probabilities `fixation` of
the pairwise comparison process with the Fermi function `Real.sigmoid` and the constant payoff
advantage $\delta + \theta$ of the mutant, respectively $-(\delta + \theta)$, whose step weights
are the Fermi steps `fermiStep` of the incentive chain. The frequency of cooperation is
$\rho_{D,C} / (\rho_{D,C} + \rho_{C,D})$. In the limit of rare mutation, with a single mutant
equally likely to arise in either monomorphic state, the population alternates between the two
monomorphic states, and this is the long-run fraction of time it spends in the cooperative one.
The definition accepts any $N$ and any real $\beta$, $\delta$ and $\theta$, with $x / 0$ read
as $0$ (both fixation probabilities are $0$ at $N = 0$).

Source: [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional
incentives for promoting cooperation in finite populations* (Journal of Mathematical Biology 87
(2023), article 77, Section 2.2.2)][duong2023hybrid]. -/
noncomputable def cooperationFrequency (N : ℕ) (β δ θ : ℝ) : ℝ :=
  fixation Real.sigmoid β N (fun _ => δ + θ) /
    (fixation Real.sigmoid β N (fun _ => δ + θ) + fixation Real.sigmoid β N (fun _ => -(δ + θ)))

/-- **Incentive threshold for a desired frequency of cooperation.** In a population of $N$
players with payoff difference $\delta$ and selection intensity $\beta$, the threshold for the
frequency $\omega$ is

$$\theta_0(\omega) = \frac{1}{(N-1)\beta} \log\frac{\omega}{1-\omega} - \delta.$$

The definition accepts any $N$ and any real $\beta$, $\delta$ and $\omega$, with Lean's
logarithm (`Real.log 0 = 0` and `Real.log x = Real.log |x|`) and $x / 0$ read as $0$; the
threshold is meant for $N \ge 2$, $\beta > 0$ and $0 < \omega < 1$.

Source: [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional
incentives for promoting cooperation in finite populations* (Journal of Mathematical Biology 87
(2023), article 77, Section 2.2.2, Equation (6))][duong2023hybrid]. -/
noncomputable def cooperationThreshold (N : ℕ) (β δ ω : ℝ) : ℝ :=
  Real.log (ω / (1 - ω)) / (((N : ℝ) - 1) * β) - δ

/-- **Ratio of the fixation probabilities under an incentive.** In a population of $N \ge 2$
players with payoff difference $\delta$ between cooperators and defectors, incentive $\theta$ and
selection intensity $\beta$, the fixation probabilities $\rho_{D,C}$ of a single cooperator and
$\rho_{C,D}$ of a single defector, the fixation probabilities `fixation` of the pairwise
comparison process with the Fermi function `Real.sigmoid` and the constant payoff advantage
$\delta + \theta$, respectively $-(\delta + \theta)$, satisfy
$\rho_{D,C} / \rho_{C,D} = e^{\beta(N-1)(\delta + \theta)}$. This is the corollary of
`Domains.Biology.Ecology.PairwiseComparisonRanking.fermi_rank_invariance` for a constant payoff
advantage.

Source: [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional
incentives for promoting cooperation in finite populations* (Journal of Mathematical Biology 87
(2023), article 77, Section 2.2.2, Equation (5))][duong2023hybrid]. -/
theorem fixation_div_fixation {N : ℕ} (hN : 2 ≤ N) (β δ θ : ℝ) :
    fixation Real.sigmoid β N (fun _ => δ + θ) / fixation Real.sigmoid β N (fun _ => -(δ + θ)) =
      Real.exp (β * ((N : ℝ) - 1) * (δ + θ)) := by
  have h := ((fermi_rank_invariance (N := N) (by omega) (fun _ => δ + θ) (μ := 1) one_pos
    le_rfl).2.2.2 β).1
  rw [h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N)]
  push_cast
  ring_nf

/-- **Frequency of cooperation at or above the incentive threshold.** In a population of
$N \ge 2$ players with payoff difference $\delta$, incentive $\theta$ and selection intensity
$\beta > 0$, and for $0 < \omega < 1$, the long-run frequency of cooperation
`cooperationFrequency N β δ θ` is at least $\omega$ if and only if
$\theta \ge \theta_0(\omega)$ = `cooperationThreshold N β δ ω`.

Source: [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional
incentives for promoting cooperation in finite populations* (Journal of Mathematical Biology 87
(2023), article 77, Section 2.2.2, Equations (5) and (6))][duong2023hybrid]. -/
theorem le_cooperationFrequency_iff {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) (δ θ : ℝ)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    ω ≤ cooperationFrequency N β δ θ ↔ cooperationThreshold N β δ ω ≤ θ := by
  have hN0 : N ≠ 0 := by omega
  have hρ : 0 < fixation Real.sigmoid β N (fun _ => δ + θ) :=
    fixation_pos (fun x => Real.sigmoid_pos x) hN0
  have hρ' : 0 < fixation Real.sigmoid β N (fun _ => -(δ + θ)) :=
    fixation_pos (fun x => Real.sigmoid_pos x) hN0
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set y := β * ((N : ℝ) - 1) * (δ + θ) with hy
  have he := Real.exp_pos y
  have hfreq : cooperationFrequency N β δ θ = Real.exp y / (Real.exp y + 1) := by
    rw [cooperationFrequency, ← fixation_div_fixation hN β δ θ]
    field_simp
  rw [hfreq, cooperationThreshold, le_div_iff₀ (by positivity), sub_le_iff_le_add,
    div_le_iff₀ (by positivity), show (θ + δ) * (((N : ℝ) - 1) * β) = y by rw [hy]; ring,
    Real.log_le_iff_le_exp (div_pos hω0 (by linarith)), div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Hybrid cost equals the reward cost when reward is much more efficient.** In a population of
$N \ge 2$ players with payoff difference $\delta$, any incentive $\theta$, selection intensity
$\beta$ and efficiency ratios $a, b > 0$ with $b/a \le 1/(N-1)$, the expected total cost of the
hybrid incentive equals that of reward alone, $E_{\mathrm{mix}}(\theta) = E_r(\theta)$. Here
$E_r(\theta)$, the expected total cost of paying $\theta/a$ to reward each cooperator, is
`expectedCost true N β δ θ` divided by $a$.

Source: [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional
incentives for promoting cooperation in finite populations* (Journal of Mathematical Biology 87
(2023), article 77, Proposition 1)][duong2023hybrid]. -/
theorem hybridCost_eq_reward {N : ℕ} (hN : 2 ≤ N) (β δ θ : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : b / a ≤ 1 / ((N : ℝ) - 1)) :
    hybridCost N β δ θ a b = expectedCost true N β δ θ / a := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [div_le_div_iff₀ ha hN1, one_mul] at hab
  have hmin : ∀ i : Fin (N - 1),
      min (((i.val : ℝ) + 1) / a) (((N : ℝ) - ((i.val : ℝ) + 1)) / b) =
        ((i.val : ℝ) + 1) / a := by
    intro i
    have hi : (i.val : ℝ) + 1 + 1 ≤ N := by
      have h : i.val + 1 + 1 ≤ N := by omega
      exact_mod_cast h
    refine min_eq_left ((div_le_div_iff₀ ha hb).2 ?_)
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (i.val : ℝ) + 1 ≤ (N : ℝ) - 1) hb.le,
      mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (N : ℝ) - ((i.val : ℝ) + 1)) ha.le]
  simp only [hybridCost, expectedCost, hN, dite_true, ite_true, hmin]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Hybrid cost equals the punishment cost when punishment is much more efficient.** In a
population of $N \ge 2$ players with payoff difference $\delta$, any incentive $\theta$, selection
intensity $\beta$ and efficiency ratios $a, b > 0$ with $b/a \ge N - 1$, the expected total cost of
the hybrid incentive equals that of punishment alone, $E_{\mathrm{mix}}(\theta) = E_p(\theta)$. Here
$E_p(\theta)$, the expected total cost of paying $\theta/b$ to punish each defector, is
`expectedCost false N β δ θ` divided by $b$.

Source: [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid institutional
incentives for promoting cooperation in finite populations* (Journal of Mathematical Biology 87
(2023), article 77, Proposition 1)][duong2023hybrid]. -/
theorem hybridCost_eq_punishment {N : ℕ} (hN : 2 ≤ N) (β δ θ : ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : (N : ℝ) - 1 ≤ b / a) :
    hybridCost N β δ θ a b = expectedCost false N β δ θ / b := by
  rw [le_div_iff₀ ha] at hab
  have hmin : ∀ i : Fin (N - 1),
      min (((i.val : ℝ) + 1) / a) (((N : ℝ) - ((i.val : ℝ) + 1)) / b) =
        ((N : ℝ) - ((i.val : ℝ) + 1)) / b := by
    intro i
    have hi : (i.val : ℝ) + 1 + 1 ≤ N := by
      have h : i.val + 1 + 1 ≤ N := by omega
      exact_mod_cast h
    refine min_eq_right ((div_le_div_iff₀ hb ha).2 ?_)
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (N : ℝ) - ((i.val : ℝ) + 1) ≤ (N : ℝ) - 1)
      ha.le, mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ (i.val : ℝ) + 1) hb.le]
  simp only [hybridCost, expectedCost, hN, dite_true, Bool.false_eq_true, ite_false, hmin]
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **No incentive, no cost.** In a population of $N$ players with payoff difference $\delta$,
selection intensity $\beta$ and efficiency ratios $a, b$, at incentive $\theta = 0$ the expected
total costs of the hybrid incentive, of reward alone and of punishment alone,
$E_{\mathrm{mix}}(0)$, $E_r(0)$ = `expectedCost true N β δ 0` divided by $a$ and $E_p(0)$ =
`expectedCost false N β δ 0` divided by $b$, are all zero.

Source: derived here, from [M. H. Duong, C. M. Durbac and T. A. Han, *Cost optimisation of hybrid
institutional incentives for promoting cooperation in finite populations* (Journal of
Mathematical Biology 87 (2023), article 77, Section 2, Equations (2) and (3))][duong2023hybrid].
-/
theorem hybridCost_zero (N : ℕ) (β δ a b : ℝ) :
    hybridCost N β δ 0 a b = 0 ∧ expectedCost true N β δ 0 / a = 0 ∧
      expectedCost false N β δ 0 / b = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [hybridCost, expectedCost]
      split_ifs <;> simp

end Domains.Biology.Dynamics.InstitutionalIncentiveCost
