/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Probability.Statistics.ErrorsInVariables.LogisticCalibration

/-! # Which reward for the one who writes the problems

In self-play for reasoning, a proposer writes problems and a solver learns to solve them. What
should the proposer be paid for: for the problems that the solver fails, for the problems whose
outcome is most uncertain, or for the progress that the solver makes on them? This module compares
the three rewards in a simple model.

The solver has a real ability $\theta$. A problem is either a problem of real difficulty $d$,
solved with probability $\sigma(\theta - d)$, where $\sigma(z) = 1/(1 + e^{-z})$, or the coin
problem, whose right answer is random: it is solved with probability $1/2$ whatever the ability.
One exact gradient step of size $\eta$ on the success probability of a problem of difficulty $d$
changes $\theta$ into $\theta + \eta\, p(1 - p)$ with $p = \sigma(\theta - d)$, and a step on the
coin problem changes nothing. The proposer knows the exact success probabilities and has a finite
set of allowed problems. In a run, at every step $t = 0, 1, \dots$ the proposer writes an allowed
problem of largest reward at the current ability $\theta_t$, with ties broken in any way, and the
solver takes one step on it, which gives $\theta_{t+1}$.

* `failure_reward`: for $\eta \ge 0$, paid for failures, $1 - p$, the proposer writes the hardest
  problem, of difficulty $d_{\max}$, as long as the ability is below $d_{\max}$; each step raises
  the ability by at most $\eta e^{\theta_t - d_{\max}}$, so reaching $d_{\max}$ takes $T$ steps with
  $\eta T \ge e^{d_{\max} - \theta_0} - 1$: a time exponential in the distance.
* `uncertainty_reward`: paid for uncertainty, $p(1 - p)$, which is at most $1/4$ and equal to $1/4$
  only for the coin problem and for a difficulty equal to the ability, the proposer who may use the
  coin problem writes only coin problems when the initial ability is not one of the difficulties,
  and the ability never changes.
* `progress_reward`: for $\eta > 0$, paid for progress, the increase of the success probability on
  the written problem after the step, the proposer never writes the coin problem when a difficulty
  is allowed; the progress is at most a quarter of the gain of ability, and at least
  $\eta e^{-2s - \eta/4}/16$ on a difficulty within $s$ of the ability, so while some allowed
  difficulty is within $s$ of the ability, every step raises it by at least
  $\eta e^{-2s - \eta/4}/4$.

**Reading.** With the coin available and no difficulty equal to the initial ability, uncertainty
forces the coin, like an agent rewarded for surprise that stays in front of a source of noise; with
a difficulty available and $\eta > 0$, progress excludes it, since nothing can be learned from a
random answer. With the coin problem allowed, the proposer paid for failures writes only coin
problems once the ability exceeds $d_{\max}$, since the coin then pays $1/2$, more than every
difficulty, and the ability stops (not formalized). Nothing is claimed on how progress can be
measured with few samples, on several solvers, or on language models.

## References

* A. Zhao and others, *Absolute Zero: Reinforced Self-play Reasoning with Zero Data*, 2025 (not
  read; unverified)
* P.-Y. Oudeyer, F. Kaplan and V. V. Hafner, *Intrinsic Motivation Systems for Autonomous Mental
  Development*, IEEE Transactions on Evolutionary Computation 11, 2007 (not read; unverified)
-/

@[expose] public section

open Real

namespace Cslib.MachineLearning.VerifiableRewards.ProblemProposer

/-- **Success probability of a problem.** The solver has a real ability $\theta$. A problem is
either a problem of real difficulty $d$ or the coin problem, whose right answer is random. The
problem of difficulty $d$ is solved with probability $\sigma(\theta - d)$, where
$\sigma(z) = 1/(1 + e^{-z})$, and the coin problem with probability $1/2$, whatever the ability.

Source: introduced here. Background: A. Zhao and others, *Absolute Zero: Reinforced Self-play
Reasoning with Zero Data*, 2025 (not read; unverified). -/
noncomputable def successProb (θ : ℝ) : Option ℝ → ℝ
  | some d => sigmoid (θ - d)
  | none => 1 / 2

/-- **Ability after one gradient step.** For a step size $\eta$ and a real ability $\theta$, one
exact gradient step on the success probability $\sigma(\theta - d)$ of a problem of difficulty $d$,
where $\sigma(z) = 1/(1 + e^{-z})$, changes the ability into
$\theta + \eta\, \sigma(\theta - d)\,(1 - \sigma(\theta - d))$, since the derivative of $\sigma$ is
$\sigma (1 - \sigma)$. A step on the coin problem, whose success probability $1/2$ does not depend
on the ability, leaves the ability unchanged.

Source: introduced here. Background: A. Zhao and others, *Absolute Zero: Reinforced Self-play
Reasoning with Zero Data*, 2025 (not read; unverified). -/
noncomputable def abilityStep (η θ : ℝ) : Option ℝ → ℝ
  | some d => θ + η * (sigmoid (θ - d) * (1 - sigmoid (θ - d)))
  | none => θ

/-- **Runs of a proposer.** Let $R(\theta, P)$ be the reward of the proposer for writing the problem
$P$ when the solver has the ability $\theta$, $A$ a finite set of allowed problems, each a problem
of real difficulty or the coin problem, and $\eta$ a step size. Sequences of abilities $\theta_0,
\theta_1, \dots$ and of problems $P_0, P_1, \dots$ form a run when, at every step $t$:

1. $P_t$ is allowed;
2. $R(\theta_t, P) \le R(\theta_t, P_t)$ for every allowed problem $P$, with ties broken in any way;
3. $\theta_{t+1}$ is the ability after one exact gradient step of size $\eta$ on the success
  probability of $P_t$: $\theta_t + \eta\, p(1 - p)$ with $p = \sigma(\theta_t - d)$ for a problem
  of difficulty $d$, where $\sigma(z) = 1/(1 + e^{-z})$, and $\theta_t$ for the coin problem.

Source: introduced here. Background: A. Zhao and others, *Absolute Zero: Reinforced Self-play
Reasoning with Zero Data*, 2025 (not read; unverified). -/
def IsProposerRun (R : ℝ → Option ℝ → ℝ) (A : Finset (Option ℝ)) (η : ℝ) (θ : ℕ → ℝ)
    (q : ℕ → Option ℝ) : Prop :=
  ∀ t, q t ∈ A ∧ (∀ q' ∈ A, R (θ t) q' ≤ R (θ t) (q t)) ∧ θ (t + 1) = abilityStep η (θ t) (q t)

/-! ### The slope of the logistic function -/

-- The slope `σ(x)(1 - σ(x))` of the logistic function is at most `1/4`, with equality only at `0`.
private theorem sigmoid_mul_one_sub_le (x : ℝ) : sigmoid x * (1 - sigmoid x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (sigmoid x - 1 / 2)]

private theorem sigmoid_mul_one_sub_eq_iff (x : ℝ) :
    sigmoid x * (1 - sigmoid x) = 1 / 4 ↔ x = 0 := by
  constructor
  · intro h
    have h2 : (sigmoid x - 1 / 2) ^ 2 = 0 := by nlinarith
    have h3 : sigmoid x = sigmoid 0 := by
      rw [sigmoid_zero]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      linarith
    exact sigmoid_injective h3
  · rintro rfl
    rw [sigmoid_zero]
    norm_num

-- The slope is positive.
private theorem sigmoid_mul_one_sub_pos (x : ℝ) : 0 < sigmoid x * (1 - sigmoid x) :=
  mul_pos (sigmoid_pos x) (by linarith [sigmoid_lt_one x])

-- The logistic function is at least `e^{-|y|}/2`.
private theorem exp_neg_abs_div_two_le_sigmoid (y : ℝ) : exp (-|y|) / 2 ≤ sigmoid y := by
  rw [sigmoid_def, le_inv_comm₀ (by positivity) (by positivity), inv_div, div_eq_mul_inv,
    ← exp_neg, neg_neg]
  have h1 : 1 ≤ exp |y| := one_le_exp (abs_nonneg y)
  have h2 : exp (-y) ≤ exp |y| := exp_le_exp.2 (neg_le_abs y)
  linarith

-- The slope is at least `e^{-|x|}/4`.
private theorem exp_neg_abs_div_four_le (x : ℝ) :
    exp (-|x|) / 4 ≤ sigmoid x * (1 - sigmoid x) := by
  rw [← sigmoid_neg]
  rcases le_total 0 x with hx | hx
  · have h1 : 1 / 2 ≤ sigmoid x := by rw [← inv_eq_one_div, ← sigmoid_zero]; exact sigmoid_le hx
    have h2 := exp_neg_abs_div_two_le_sigmoid (-x)
    rw [abs_neg] at h2
    nlinarith [exp_pos (-|x|)]
  · have h1 : 1 / 2 ≤ sigmoid (-x) := by
      rw [← inv_eq_one_div, ← sigmoid_zero]; exact sigmoid_le (by linarith)
    have h2 := exp_neg_abs_div_two_le_sigmoid x
    nlinarith [exp_pos (-|x|)]

-- Mean value theorem for the logistic function on `[x, x + Δ]`, `Δ > 0`.
private theorem exists_sigmoid_add_sub {x Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ c, x < c ∧ c < x + Δ ∧ sigmoid (x + Δ) - sigmoid x = sigmoid c * (1 - sigmoid c) * Δ := by
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope sigmoid
    (fun c ↦ sigmoid c * (1 - sigmoid c)) (by linarith : x < x + Δ)
    continuous_sigmoid.continuousOn fun c _ ↦ hasDerivAt_sigmoid c
  refine ⟨c, hc1, hc2, ?_⟩
  rw [hc, add_sub_cancel_left, div_mul_cancel₀ _ hΔ.ne']

/-- **A proposer paid for failures, $1 - p$, writes the hardest problem as long as the solver is
below its difficulty $d_{\max}$, and with steps of size $\eta \ge 0$ the solver needs $T$ steps with
$\eta T \ge e^{d_{\max} - \theta_0} - 1$ to reach it.** The solver has a real ability $\theta$. A
problem is either a problem of real difficulty $d$, solved with probability $\sigma(\theta - d)$,
where $\sigma(z) = 1/(1 + e^{-z})$, or the coin problem, whose right answer is random: it is solved
with probability $1/2$ whatever the ability. One exact gradient step of size $\eta$ on the success
probability of a problem of difficulty $d$ changes $\theta$ into $\theta + \eta\, p(1 - p)$ with
$p = \sigma(\theta - d)$, and a step on the coin problem changes nothing. The proposer knows the
exact success probabilities and has a finite set of allowed problems. In a run, at every step
$t = 0, 1, \dots$ the proposer writes an allowed problem of largest reward at the current ability
$\theta_t$, with ties broken in any way, and the solver takes one step on it, which gives
$\theta_{t+1}$.

Let the set of allowed problems contain a problem of difficulty $d_{\max}$ and no problem of larger
difficulty, and let the reward be the failure probability $1 - p$, which is $1/2$ for the coin
problem. Then:

1. at every ability, every other allowed difficulty pays strictly less than $d_{\max}$;
2. at every ability $\theta < d_{\max}$, the coin problem pays strictly less than $d_{\max}$;
3. for every run with $\eta \ge 0$, every step raises the ability by at most
  $\eta\, e^{\theta_t - d_{\max}}$;
4. $e^{d_{\max} - \theta_T} \ge e^{d_{\max} - \theta_0} - \eta T$ for every $T$;
5. if $\theta_T \ge d_{\max}$, that is, if the success probability on the hardest problem has
  reached $1/2$, then $\eta T \ge e^{d_{\max} - \theta_0} - 1$.

Source: derived here. Background: A. Zhao and others, *Absolute Zero: Reinforced Self-play
Reasoning with Zero Data*, 2025 (not read; unverified); P.-Y. Oudeyer, F. Kaplan and V. V. Hafner,
*Intrinsic Motivation Systems for Autonomous Mental Development*, IEEE Transactions on
Evolutionary Computation 11, 2007 (not read; unverified). -/
theorem failure_reward {A : Finset (Option ℝ)} {dmax : ℝ} (hmax : some dmax ∈ A)
    (hle : ∀ d, some d ∈ A → d ≤ dmax) :
    (∀ θ d, some d ∈ A → d ≠ dmax →
      1 - successProb θ (some d) < 1 - successProb θ (some dmax)) ∧
    (∀ θ, θ < dmax → 1 - successProb θ none < 1 - successProb θ (some dmax)) ∧
    ∀ {η : ℝ}, 0 ≤ η → ∀ {θ : ℕ → ℝ} {q : ℕ → Option ℝ},
      IsProposerRun (fun θ q ↦ 1 - successProb θ q) A η θ q →
      (∀ t, θ (t + 1) - θ t ≤ η * exp (θ t - dmax)) ∧
      (∀ T : ℕ, exp (dmax - θ 0) - η * T ≤ exp (dmax - θ T)) ∧
      (∀ T : ℕ, dmax ≤ θ T → exp (dmax - θ 0) - 1 ≤ η * T) := by
  have item1 : ∀ θ d, some d ∈ A → d ≠ dmax →
      1 - successProb θ (some d) < 1 - successProb θ (some dmax) := by
    intro θ d hd hne
    simp only [successProb]
    have : d < dmax := lt_of_le_of_ne (hle d hd) hne
    linarith [sigmoid_lt (by linarith : θ - dmax < θ - d)]
  refine ⟨item1, fun θ hθ ↦ ?_, fun {η} hη {θ} {q} hrun ↦ ?_⟩
  · simp only [successProb]
    have : sigmoid (θ - dmax) < sigmoid 0 := sigmoid_lt (by linarith)
    rw [sigmoid_zero] at this
    linarith
  -- The proposer chooses the hardest problem or the coin.
  have hchoice : ∀ t, q t = none ∨ q t = some dmax := by
    intro t
    obtain ⟨hmem, hbest, -⟩ := hrun t
    rcases hq : q t with _ | d
    · exact Or.inl rfl
    · refine Or.inr ?_
      by_contra hne
      have hd : some d ∈ A := hq ▸ hmem
      have h1 := item1 (θ t) d hd fun h ↦ hne (by rw [h])
      have h2 := hbest (some dmax) hmax
      rw [hq] at h2
      linarith
  -- One step decreases the potential `exp (dmax - θ)` by at most `η`.
  have hstep : ∀ t, θ (t + 1) - θ t ≤ η * exp (θ t - dmax) ∧
      exp (dmax - θ t) - η ≤ exp (dmax - θ (t + 1)) := by
    intro t
    have hθ := (hrun t).2.2
    rcases hchoice t with h | h <;> rw [h] at hθ <;> simp only [abilityStep] at hθ <;> rw [hθ]
    · exact ⟨by simp only [sub_self]; positivity, by linarith⟩
    set x := θ t - dmax with hx
    have hs0 := sigmoid_pos x
    have hs1 := sigmoid_lt_one x
    have hg0 : 0 ≤ η * (sigmoid x * (1 - sigmoid x)) :=
      mul_nonneg hη (sigmoid_mul_one_sub_pos x).le
    refine ⟨?_, ?_⟩
    · have hle1 : sigmoid x * (1 - sigmoid x) ≤ exp x := by
        have :=
          MathlibExt.Probability.Statistics.ErrorsInVariables.LogisticCalibration.sigmoid_le_exp x
        nlinarith
      have : θ t + η * (sigmoid x * (1 - sigmoid x)) - θ t = η * (sigmoid x * (1 - sigmoid x)) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hle1 hη
    · -- `e^{-x} σ(x) (1 - σ(x)) = σ(-x)^2 ≤ 1`.
      have hneg : exp (-x) * (sigmoid x * (1 - sigmoid x)) ≤ 1 := by
        have h := sigmoid_mul_rexp_neg x
        rw [sigmoid_neg] at h
        nlinarith
      have hexp : exp (dmax - (θ t + η * (sigmoid x * (1 - sigmoid x)))) =
          exp (-x) * exp (-(η * (sigmoid x * (1 - sigmoid x)))) := by
        rw [← exp_add, hx]
        ring_nf
      rw [hexp, show dmax - θ t = -x by rw [hx]; ring]
      have h1 := add_one_le_exp (-(η * (sigmoid x * (1 - sigmoid x))))
      have hepos := exp_pos (-x)
      nlinarith [mul_le_mul_of_nonneg_left hneg hη]
  have hpot : ∀ T : ℕ, exp (dmax - θ 0) - η * T ≤ exp (dmax - θ T) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      push_cast
      linarith [(hstep T).2]
  refine ⟨fun t ↦ (hstep t).1, hpot, fun T hT ↦ ?_⟩
  have h1 : exp (dmax - θ T) ≤ 1 := exp_le_one_iff.2 (by linarith)
  linarith [hpot T]

/-- **A proposer paid for uncertainty, $p(1 - p)$, who may use a coin problem writes only coin
problems when the initial ability is not one of the difficulties, and the ability never changes.**
The solver has a real ability $\theta$. A problem is either a problem of real difficulty $d$, solved
with probability $\sigma(\theta - d)$, where $\sigma(z) = 1/(1 + e^{-z})$, or the coin problem,
whose right answer is random: it is solved with probability $1/2$ whatever the ability. One exact
gradient step of size $\eta$ on the success probability of a problem of difficulty $d$ changes
$\theta$ into $\theta + \eta\, p(1 - p)$ with $p = \sigma(\theta - d)$, and a step on the coin
problem changes nothing. The proposer knows the exact success probabilities and has a finite set of
allowed problems. In a run, at every step $t = 0, 1, \dots$ the proposer writes an allowed problem
of largest reward at the current ability $\theta_t$, with ties broken in any way, and the solver
takes one step on it, which gives $\theta_{t+1}$.

Let the reward be $p(1 - p)$, where $p$ is the success probability of the problem. Then:

1. at every ability, every problem pays at most $1/4$;
2. a problem pays exactly $1/4$ if and only if it is the coin problem or a problem whose difficulty
  equals the ability;
3. if the coin problem is allowed and the initial ability $\theta_0$ is not the difficulty of an
  allowed problem, then in every run, for every step size, the proposer writes the coin problem at
  every step and the ability stays $\theta_0$.

When $\theta_0$ is the difficulty of an allowed problem, that problem and the coin problem tie, and
nothing is claimed.

Source: derived here. Background: A. Zhao and others, *Absolute Zero: Reinforced Self-play
Reasoning with Zero Data*, 2025 (not read; unverified); P.-Y. Oudeyer, F. Kaplan and V. V. Hafner,
*Intrinsic Motivation Systems for Autonomous Mental Development*, IEEE Transactions on
Evolutionary Computation 11, 2007 (not read; unverified). -/
theorem uncertainty_reward :
    (∀ θ q, successProb θ q * (1 - successProb θ q) ≤ 1 / 4) ∧
    (∀ θ q, successProb θ q * (1 - successProb θ q) = 1 / 4 ↔ q = none ∨ q = some θ) ∧
    ∀ {A : Finset (Option ℝ)} {η : ℝ} {θ : ℕ → ℝ} {q : ℕ → Option ℝ}, none ∈ A →
      IsProposerRun (fun θ q ↦ successProb θ q * (1 - successProb θ q)) A η θ q →
      some (θ 0) ∉ A → ∀ t, q t = none ∧ θ t = θ 0 := by
  have item1 : ∀ θ q, successProb θ q * (1 - successProb θ q) ≤ 1 / 4 := by
    intro θ q
    cases q with
    | none => simp only [successProb]; norm_num
    | some d => exact sigmoid_mul_one_sub_le _
  have item2 : ∀ θ q, successProb θ q * (1 - successProb θ q) = 1 / 4 ↔
      q = none ∨ q = some θ := by
    intro θ q
    cases q with
    | none => simp only [successProb, true_or, iff_true]; norm_num
    | some d =>
      simp only [successProb, reduceCtorEq, false_or, Option.some.injEq]
      rw [sigmoid_mul_one_sub_eq_iff, sub_eq_zero, eq_comm]
  refine ⟨item1, item2, fun {A} {η} {θ} {q} hcoin hrun hθ0 ↦ ?_⟩
  -- While the ability is `θ 0`, the coin is the only best choice and the ability stays.
  have hq : ∀ t, θ t = θ 0 → q t = none := by
    intro t ht
    obtain ⟨hmem, hbest, -⟩ := hrun t
    have h1 := hbest none hcoin
    have h2 := item1 (θ t) (q t)
    have h3 : successProb (θ t) none * (1 - successProb (θ t) none) = 1 / 4 := by
      simp only [successProb]; norm_num
    rcases (item2 (θ t) (q t)).1 (by linarith) with h | h
    · exact h
    · exact absurd (ht ▸ h ▸ hmem) hθ0
  intro t
  induction t with
  | zero => exact ⟨hq 0 rfl, rfl⟩
  | succ t ih =>
    have hnext : θ (t + 1) = θ 0 := by
      rw [(hrun t).2.2, ih.1, abilityStep, ih.2]
    exact ⟨hq (t + 1) hnext, hnext⟩

/-- **With positive step size $\eta$, a proposer paid for the progress of the solver never writes
the coin problem when a difficulty is allowed, and while some difficulty is within $s$ of the
ability every step raises it by at least $\eta e^{-2s - \eta/4}/4$.** The solver has a real ability
$\theta$. A problem is either a problem of real difficulty $d$, solved with probability
$\sigma(\theta - d)$, where $\sigma(z) = 1/(1 + e^{-z})$, or the coin problem, whose right answer is
random: it is solved with probability $1/2$ whatever the ability. One exact gradient step of size
$\eta$ on the success probability of a problem of difficulty $d$ changes $\theta$ into
$\theta + \eta\, p(1 - p)$ with $p = \sigma(\theta - d)$, and a step on the coin problem changes
nothing. The proposer knows the exact success probabilities and has a finite set of allowed
problems. In a run, at every step $t = 0, 1, \dots$ the proposer writes an allowed problem of
largest reward at the current ability $\theta_t$, with ties broken in any way, and the solver takes
one step on it, which gives $\theta_{t+1}$.

Let the reward be the progress, the success probability of the written problem after the step
minus its success probability before. Then, for every real $\eta$:

1. the coin problem has progress $0$;
2. if $\eta > 0$, every problem of difficulty $d$ has positive progress;
3. if $\eta \ge 0$, four times the progress of every problem is at most the gain of ability that
  the step on it brings;
4. if $\eta > 0$, a problem of difficulty $d$ with $|\theta - d| \le s$ has progress at least
  $\eta\, e^{-2s - \eta/4}/16$;
5. if $\eta > 0$, in every run the coin problem is never written when some difficulty is allowed,
  and if at every step $t < T$ some allowed difficulty is within $s$ of $\theta_t$, then
  $\theta_T \ge \theta_0 + T \eta\, e^{-2s - \eta/4}/4$.

Source: derived here. Background: A. Zhao and others, *Absolute Zero: Reinforced Self-play
Reasoning with Zero Data*, 2025 (not read; unverified); P.-Y. Oudeyer, F. Kaplan and V. V. Hafner,
*Intrinsic Motivation Systems for Autonomous Mental Development*, IEEE Transactions on
Evolutionary Computation 11, 2007 (not read; unverified). -/
theorem progress_reward (η : ℝ) :
    let R : ℝ → Option ℝ → ℝ := fun θ q ↦ successProb (abilityStep η θ q) q - successProb θ q
    (∀ θ, R θ none = 0) ∧
    (0 < η → ∀ θ d, 0 < R θ (some d)) ∧
    (0 ≤ η → ∀ θ q, 4 * R θ q ≤ abilityStep η θ q - θ) ∧
    (0 < η → ∀ θ d s, |θ - d| ≤ s → η * exp (-(2 * s) - η / 4) / 16 ≤ R θ (some d)) ∧
    (0 < η → ∀ {A : Finset (Option ℝ)} {θ : ℕ → ℝ} {q : ℕ → Option ℝ}, IsProposerRun R A η θ q →
      (∀ t, (∃ d, some d ∈ A) → q t ≠ none) ∧
      ∀ (s : ℝ) (T : ℕ), (∀ t < T, ∃ d, some d ∈ A ∧ |θ t - d| ≤ s) →
        θ 0 + T * (η * exp (-(2 * s) - η / 4) / 4) ≤ θ T) := by
  intro R
  -- The progress on a problem of difficulty `d`.
  have hRd : ∀ θ d, R θ (some d) = sigmoid (θ - d + η * (sigmoid (θ - d) * (1 - sigmoid (θ - d))))
      - sigmoid (θ - d) := by
    intro θ d
    simp only [R, successProb, abilityStep]
    ring_nf
  have item1 : ∀ θ, R θ none = 0 := fun θ ↦ by simp [R, successProb, abilityStep]
  have item2 : 0 < η → ∀ θ d, 0 < R θ (some d) := by
    intro hη θ d
    rw [hRd, sub_pos]
    exact sigmoid_lt (by linarith [mul_pos hη (sigmoid_mul_one_sub_pos (θ - d))])
  have item3 : 0 ≤ η → ∀ θ q, 4 * R θ q ≤ abilityStep η θ q - θ := by
    intro hη θ q
    cases q with
    | none => simp [item1, abilityStep]
    | some d =>
      rw [hRd]
      simp only [abilityStep, add_sub_cancel_left]
      set Δ := η * (sigmoid (θ - d) * (1 - sigmoid (θ - d))) with hΔ
      rcases (mul_nonneg hη (sigmoid_mul_one_sub_pos (θ - d)).le).lt_or_eq with hΔ0 | hΔ0
      · obtain ⟨c, -, -, hc⟩ := exists_sigmoid_add_sub (x := θ - d) hΔ0
        rw [hc]
        nlinarith [sigmoid_mul_one_sub_le c]
      · rw [hΔ, ← hΔ0]
        simp
  have item4 : 0 < η → ∀ θ d s, |θ - d| ≤ s → η * exp (-(2 * s) - η / 4) / 16 ≤ R θ (some d) := by
    intro hη θ d s hs
    rw [hRd]
    set x := θ - d with hx
    set Δ := η * (sigmoid x * (1 - sigmoid x)) with hΔ
    have hΔ0 : 0 < Δ := mul_pos hη (sigmoid_mul_one_sub_pos x)
    have hΔ1 : Δ ≤ η / 4 := by
      have := mul_le_mul_of_nonneg_left (sigmoid_mul_one_sub_le x) hη.le
      linarith
    -- `Δ ≥ η e^{-s}/4`.
    have hΔ2 : η * exp (-s) / 4 ≤ Δ := by
      have h1 := exp_neg_abs_div_four_le x
      have h2 : exp (-s) ≤ exp (-|x|) := exp_le_exp.2 (by linarith)
      have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : exp (-|x|) ≤ 4 * (sigmoid x *
        (1 - sigmoid x)))) hη.le
      linarith
    obtain ⟨c, hc1, hc2, hc⟩ := exists_sigmoid_add_sub (x := x) hΔ0
    rw [hc]
    -- At the intermediate point `c`, `|c| ≤ s + η/4`.
    have hcabs : |c| ≤ s + η / 4 := by
      rw [abs_le] at hs ⊢
      constructor <;> linarith
    have hslope : exp (-s - η / 4) / 4 ≤ sigmoid c * (1 - sigmoid c) := by
      have h1 := exp_neg_abs_div_four_le c
      have h2 : exp (-s - η / 4) ≤ exp (-|c|) := exp_le_exp.2 (by linarith)
      linarith
    have hprod : exp (-(2 * s) - η / 4) = exp (-s - η / 4) * exp (-s) := by
      rw [← exp_add]
      ring_nf
    rw [hprod]
    have hA : 0 ≤ exp (-s - η / 4) / 4 := by positivity
    have hB : 0 ≤ η * exp (-s) / 4 := by positivity
    calc η * (exp (-s - η / 4) * exp (-s)) / 16
        = (exp (-s - η / 4) / 4) * (η * exp (-s) / 4) := by ring
      _ ≤ (sigmoid c * (1 - sigmoid c)) * Δ := mul_le_mul hslope hΔ2 hB
          (sigmoid_mul_one_sub_pos c).le
  refine ⟨item1, item2, item3, item4, fun hη {A} {θ} {q} hrun ↦ ⟨?_, ?_⟩⟩
  · intro t ⟨d, hd⟩ hnone
    obtain ⟨-, hbest, -⟩ := hrun t
    have h1 := hbest (some d) hd
    rw [hnone, item1] at h1
    linarith [item2 hη (θ t) d]
  · intro s T hT
    induction T with
    | zero => simp
    | succ T ih =>
      have ih := ih fun t ht ↦ hT t (by omega)
      obtain ⟨d, hd, hds⟩ := hT T (by omega)
      obtain ⟨-, hbest, hθ⟩ := hrun T
      have h1 := item3 hη.le (θ T) (q T)
      have h2 := hbest (some d) hd
      have h3 := item4 hη (θ T) d s hds
      rw [← hθ] at h1
      push_cast
      linarith

end Cslib.MachineLearning.VerifiableRewards.ProblemProposer
