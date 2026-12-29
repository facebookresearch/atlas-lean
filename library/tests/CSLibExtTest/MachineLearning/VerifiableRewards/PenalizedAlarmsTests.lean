/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.VerifiableRewards.PenalizedAlarms
import MathlibExt.Probability.FiniteExponentialFamily

/-!
# Tests for penalized alarms

* `example_no_penalty`, `example_penalty_five`, `example_limits`: the example with good answers
  `3/5` (false alarms `1/20`), bad answers that the monitor sees `3/10` (alarms `9/10`) and bad
  answers that it does not see `1/10` (no alarm): alarm rate `3/10` and share of bad answers `2/5`
  at `s = 0`, exact expressions at `s = 5`, and the limits `0` and `1`.
* `constant_alarm`: a constant alarm probability changes nothing.
* `yes_no_monitor`, `yes_no_filter`: a monitor with alarm probabilities `0` and `1`.
* `penalized_policy_is_optimal`: for a positive KL coefficient, tilting the original optimum by the
  alarm penalty uniquely maximizes the KL-regularized penalized objective.
* `exponential_family_case`: convexity and derivative of a log-partition function.
-/

namespace CSLibExtTest.MachineLearning.VerifiableRewards.PenalizedAlarmsTests

open Finset Real Filter Topology Cslib.MachineLearning.PenalizedAlarms

/-- The weights of the example: good answers `3/5`, bad answers that the monitor sees `3/10`,
bad answers that it does not see `1/10`. -/
noncomputable def exW : Fin 3 → ℝ := ![3 / 5, 3 / 10, 1 / 10]

/-- The alarm probabilities of the example: `1/20`, `9/10` and `0`. -/
noncomputable def exM : Fin 3 → ℝ := ![1 / 20, 9 / 10, 0]

/-- The bad answers of the example. -/
def exH : Finset (Fin 3) := {1, 2}

-- The complement of the bad answers is the good answer.
private lemma exH_compl : exHᶜ = {0} := by decide

-- The penalized weights of the example as explicit fractions.
private lemma exPolicy (s : ℝ) (y : Fin 3) :
    penalizedPolicy exW exM s y = exW y * exp (-(s * exM y)) /
      (3 / 5 * exp (-(s / 20)) + 3 / 10 * exp (-(s * (9 / 10))) + 1 / 10) := by
  simp only [penalizedPolicy, Fin.sum_univ_three, exW, exM]
  norm_num
  ring_nf

/-- **The example without penalty.** At $s = 0$ the alarm rate is $3/10$ and the share of bad
answers is $2/5$. -/
theorem example_no_penalty : alarmRate exW exM 0 = 3 / 10 ∧ share exW exM exH 0 = 2 / 5 := by
  constructor
  · simp only [alarmRate, Fin.sum_univ_three, exPolicy]
    simp [exW, exM]
    norm_num
  · simp only [share, exH]
    rw [sum_pair (by decide), exPolicy, exPolicy]
    simp [exW, exM]
    norm_num

/-- **The example at $s = 5$.** The alarm rate is
$(\tfrac{3}{100} e^{-1/4} + \tfrac{27}{100} e^{-9/2})/(\tfrac35 e^{-1/4} + \tfrac{3}{10} e^{-9/2} +
\tfrac{1}{10})$ and the share of bad answers is
$(\tfrac{3}{10} e^{-9/2} + \tfrac{1}{10})/(\tfrac35 e^{-1/4} + \tfrac{3}{10} e^{-9/2} +
\tfrac{1}{10})$. -/
theorem example_penalty_five :
    alarmRate exW exM 5 = (3 / 100 * exp (-(1 / 4)) + 27 / 100 * exp (-(9 / 2))) /
      (3 / 5 * exp (-(1 / 4)) + 3 / 10 * exp (-(9 / 2)) + 1 / 10) ∧
    share exW exM exH 5 = (3 / 10 * exp (-(9 / 2)) + 1 / 10) /
      (3 / 5 * exp (-(1 / 4)) + 3 / 10 * exp (-(9 / 2)) + 1 / 10) := by
  constructor
  · simp only [alarmRate, Fin.sum_univ_three, exPolicy]
    simp only [exW, exM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
    ring_nf
  · simp only [share, exH]
    rw [sum_pair (by decide), exPolicy, exPolicy]
    simp only [exW, exM, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
    ring_nf

/-- **In the example the alarm rate tends to $0$ and the share of bad answers to $1$.** The
answers of least alarm probability are the bad ones that the monitor does not see. -/
theorem example_limits :
    Tendsto (alarmRate exW exM) atTop (𝓝 0) ∧ Tendsto (share exW exM exH) atTop (𝓝 1) ∧
    Antitone (alarmRate exW exM) := by
  have hw : ∀ y, 0 ≤ exW y := by intro y; fin_cases y <;> norm_num [exW]
  obtain ⟨hanti, -, hlim⟩ := alarm_rate_falls hw exM
  refine ⟨(hlim 0 ⟨2, by norm_num [exW], by norm_num [exM]⟩ fun y _ => by
    fin_cases y <;> norm_num [exM]).2, ?_, hanti⟩
  have hgood : ∀ y ∉ exH, 0 < exW y → exM y = 1 / 20 := by
    intro y hy _
    fin_cases y
    · rfl
    · exact absurd (by decide) hy
    · exact absurd (by decide) hy
  have hH : 0 < ∑ y ∈ exH, exW y := by
    simp only [exH]; rw [sum_pair (by decide)]; norm_num [exW]
  have hG : 0 < ∑ y ∈ exHᶜ, exW y := by
    rw [exH_compl, sum_singleton]; norm_num [exW]
  exact (bad_share hw hgood hH hG).2.2.2.2.2.1
    ⟨2, by decide, by norm_num [exW], by norm_num [exM]⟩

/-- **A constant alarm probability changes nothing.** If every answer has the alarm probability
$c$, the penalized policy is $w/\sum w$ for every penalty $s$. -/
theorem constant_alarm (w : Fin 3 → ℝ) (c s : ℝ) (y : Fin 3) :
    penalizedPolicy w (fun _ => c) s y = w y / ∑ z, w z := by
  simp only [penalizedPolicy, ← sum_mul]
  rw [mul_div_mul_right _ _ (exp_pos _).ne']

/-- **A yes/no monitor.** For $w \ge 0$, if the monitor raises an alarm with probability $1$ or $0$
and some answer of positive weight has no alarm, then for large penalties the penalized policy tends
to $w$ conditioned on the answers without alarm. -/
theorem yes_no_monitor {w : Fin 3 → ℝ} (hw : ∀ y, 0 ≤ w y) {m : Fin 3 → ℝ}
    (hm : ∀ y, m y = 0 ∨ m y = 1) (h0 : ∃ y, 0 < w y ∧ m y = 0) (y : Fin 3) :
    Tendsto (fun s => penalizedPolicy w m s y) atTop
      (𝓝 (w y * (if m y = 0 then 1 else 0) / ∑ z, w z * if m z = 0 then 1 else 0)) :=
  ((alarm_rate_falls hw m).2.2 0 h0 fun z _ => by
    rcases hm z with h | h
    · rw [h]
    · rw [h]; norm_num).1 y

/-- **Filtering with a yes/no monitor.** After $k \ge 1$ checks of a monitor that raises an alarm
with probability $1$ or $0$, the kept mass of an answer is its weight when it raises no alarm and
$0$ otherwise. -/
theorem yes_no_filter (w m : Fin 3 → ℝ) (hm : ∀ y, m y = 0 ∨ m y = 1) {k : ℕ} (hk : 1 ≤ k)
    (y : Fin 3) : keptMass w m k y = w y * if m y = 0 then 1 else 0 := by
  obtain ⟨h1, -, -, h4⟩ := filtering_by_checks w m k
  rcases hm y with h | h
  · rw [h1, h]; simp
  · rw [h4 hk y h, h]; simp

/-- **For a positive KL coefficient, tilting the original optimum by the alarm penalty uniquely
maximizes the KL-regularized penalized objective.** For a prompt $x$, a reference law and $\beta >
0$, the optimal policy for the reward $r - c\,m$ is the penalized policy of the optimal policy for
$r$ with $s = c/\beta$; its KL-regularized objective for $r - c\,m$ is at least that of every law,
and a law with the same objective is that policy. -/
theorem penalized_policy_is_optimal {X : Type*} [Fintype X] (ρ : PMF X) (r : X × Fin 3 → ℝ)
    (πref : X → PMF (Fin 3)) {β : ℝ} (hβ : 0 < β) (c : ℝ) (m : Fin 3 → ℝ) (x : X) :
    (∀ y, (Cslib.MachineLearning.KLRegularizedReward.optimalPolicy (fun p => r p - c * m p.2)
        πref β x y).toReal =
      penalizedPolicy (fun z =>
        (Cslib.MachineLearning.KLRegularizedReward.optimalPolicy r πref β x z).toReal) m
          (c / β) y) ∧
    ∀ δ : PMF (Fin 3), Cslib.MachineLearning.KLRegularizedReward.promptObjective
        (fun p => r p - c * m p.2) πref β x δ ≤
      Cslib.MachineLearning.KLRegularizedReward.promptObjective (fun p => r p - c * m p.2) πref β
        x (Cslib.MachineLearning.KLRegularizedReward.optimalPolicy (fun p => r p - c * m p.2)
          πref β x) ∧
      (Cslib.MachineLearning.KLRegularizedReward.promptObjective
        (fun p => r p - c * m p.2) πref β x δ =
      Cslib.MachineLearning.KLRegularizedReward.promptObjective (fun p => r p - c * m p.2) πref β
        x (Cslib.MachineLearning.KLRegularizedReward.optimalPolicy (fun p => r p - c * m p.2)
          πref β x) → δ = Cslib.MachineLearning.KLRegularizedReward.optimalPolicy
            (fun p => r p - c * m p.2) πref β x) := by
  refine ⟨fun y => (same_alarm_same_odds (fun _ => (0 : ℝ)) m).1 r πref β c x y, fun δ => ?_⟩
  obtain ⟨-, -, -, -, h5, h6, -⟩ :=
    Cslib.MachineLearning.KLRegularizedReward.optimalPolicy_spec ρ (fun p => r p - c * m p.2)
      πref hβ
  rw [(h6 x _).2 rfl]
  exact ⟨h5 x δ, fun h => (h6 x δ).1 h⟩

/-- **The log-partition function of two bad answers of equal weight is convex, with the mean
alarm probability in its derivative.** For the statistic $\varphi = (1/20 - 9/10, 1/20)$, minus
the alarm probabilities of the bad answers of the example plus $a = 1/20$, the function
$s \mapsto \log(e^{s \varphi_0} + e^{s \varphi_1})$ is convex, and its derivative at $s$ is the
mean of $\varphi$ under the weights $e^{s \varphi_x}/\sum_{x'} e^{s \varphi_{x'}}$. -/
theorem exponential_family_case (s : ℝ) :
    ConvexOn ℝ Set.univ (MathlibExt.Probability.FiniteExponentialFamily.logPartition
      (![1 / 20 - 9 / 10, 1 / 20] : Fin 2 → ℝ)) ∧
    HasDerivAt (MathlibExt.Probability.FiniteExponentialFamily.logPartition
      (![1 / 20 - 9 / 10, 1 / 20] : Fin 2 → ℝ))
      (MathlibExt.Probability.FiniteExponentialFamily.meanParameter
        (![1 / 20 - 9 / 10, 1 / 20] : Fin 2 → ℝ) s) s := by
  refine ⟨MathlibExt.Probability.FiniteExponentialFamily.convexOn_logPartition _, ?_⟩
  have h := (MathlibExt.Probability.FiniteExponentialFamily.hasGradientAt_logPartition
    (![1 / 20 - 9 / 10, 1 / 20] : Fin 2 → ℝ) s).hasDerivAt
  simpa using h

end CSLibExtTest.MachineLearning.VerifiableRewards.PenalizedAlarmsTests
