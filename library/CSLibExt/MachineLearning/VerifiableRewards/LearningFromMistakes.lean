/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # With a positive step and a positive baseline, sampled policy gradient learns from its mistakes
too

Two answers, one right and one wrong, have logits `θ 1` and `θ 0`. The policy samples an answer from
the softmax of the logits, gets the reward `1` for the right answer and `0` for the wrong one, and
takes one step of sampled policy gradient with a constant baseline `b`: `θ ↦ θ + η (r - b)(e_y -
π_θ)` (`logitStep`). With the log-odds `ℓ = θ 1 - θ 0`, the odds `x = e^ℓ` and the probability `p =
σ(ℓ)` of the right answer, the log-odds become `ℓ + 2η(1 - b)(1 - p)` after a right answer
(`afterRight`) and `ℓ + 2ηb p` after a wrong one (`afterWrong`). Without a baseline (`b = 0`) a
wrong answer changes nothing, so a confidently wrong policy can only wait for a right answer by
chance; with `b > 0` every wrong answer raises the odds of the right one.

* `logitStep_spec`: the update of the logits gives these two updates of the log-odds; for `η ≥ 0`
  and `0 ≤ b ≤ 1` neither outcome decreases the odds; and the expected change of the log-odds is
  `2η p (1 - p)`, whatever `b`.
* `mistakesBelow_le`: for `η > 0` and `0 < b ≤ 1`, whatever the sequence of outcomes, the number of
  wrong answers given while the odds are below `1` (while the wrong answer is the more likely one)
  is at most `⌈(1/x₀ - 1)(1 + 1/(ηb))⌉`, and at most `2/(ηb x₀) + log(ηb) + 2` when `ηb ≥ 1`: for a
  fixed `ηb` and small `x₀` this is at most of the order of `1/(ηb x₀)`. For `b = 0` it has no
  analogue, since a wrong answer then leaves the odds unchanged.
* `expectedMistakes_le`: for `η > 0`, `0 ≤ b ≤ 1` and odds `x₀ ≥ 1` at the start, the expected
  number of wrong answers in `T` attempts is at most the expected increase of the log-odds divided
  by `η`, hence at most `(1/η) log(1 + C T / x₀)` with
  `C = 2η(1 - b) e^{2η(1 - b)} + e^{2ηb} - 1`: it grows at most logarithmically with `T`.

While the odds are below `1`, a wrong answer lowers `1/x` by at least `ηb/(1 + ηb)`, since
`1 - e^{-v} ≥ v/(1 + v)`, and a right answer never raises it; when `ηb ≥ 1`, a wrong answer at odds
below `1/(ηb)` lowers `1/x` by at least `ηb/2`, and one at odds between `1/(ηb)` and `1` raises the
log-odds by at least `1`. From odds at least `1`, the expected number of wrong answers is at most
the expected increase of the log-odds over `η`, which is at most `log` of the expected odds, and
one attempt raises the expected odds by at most `C`.

## References

* J. Mei, Z. Zhong, B. Dai, A. Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic Gradient
  Succeeds for Bandits*, ICML 2023 (not read; unverified)
* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, MIT
  Press, 2018 (not read; unverified)
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.VerifiableRewards.LearningFromMistakes

/-! ### The update with a baseline -/

/-- **One step of sampled policy gradient with two answers and a baseline.** For two answers, $1$
right and $0$ wrong, logits $\theta_0, \theta_1$, a step $\eta$, a baseline $b$ and the answer $y$
given, the new logits are $\theta_z + \eta\,(r(y) - b)\,([z = y] - \pi_\theta(z))$ for $z \in \{0,
1\}$, where $r(1) = 1$, $r(0) = 0$, $[z = y]$ is $1$ if $z = y$ and $0$ otherwise, and
$\pi_\theta(z) = e^{\theta_z} / (e^{\theta_0} + e^{\theta_1})$.

Source: the update of the gradient-bandit algorithm of R. S. Sutton and A. G. Barto, *Reinforcement
Learning: An Introduction* (not read; unverified), here with two answers, the rewards $1$ and $0$
and a constant baseline $b$. -/
noncomputable def logitStep (η b : ℝ) (y : Fin 2) (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun z ↦ θ z + η * ((if y = 1 then 1 else 0) - b) * ((if z = y then 1 else 0) - softmax θ z)

/-- **Log-odds after a right answer.** For a step $\eta$, a baseline $b$ and log-odds $\ell$,
$\ell + 2\eta(1 - b)(1 - \sigma(\ell))$, where $\sigma(\ell) = 1/(1 + e^{-\ell})$.

Source: introduced here. -/
noncomputable def afterRight (η b ℓ : ℝ) : ℝ :=
  ℓ + 2 * η * (1 - b) * (1 - sigmoid ℓ)

/-- **Log-odds after a wrong answer.** For a step $\eta$, a baseline $b$ and log-odds $\ell$,
$\ell + 2\eta b\, \sigma(\ell)$, where $\sigma(\ell) = 1/(1 + e^{-\ell})$.

Source: introduced here. -/
noncomputable def afterWrong (η b ℓ : ℝ) : ℝ :=
  ℓ + 2 * η * b * sigmoid ℓ

/-- **Log-odds along a sequence of outcomes.** For a step $\eta$, a baseline $b$, log-odds $\ell_0$
and outcomes $\omega_0, \omega_1, \dots$, each right or wrong, let $\sigma(\ell) = 1/(1 +
e^{-\ell})$, $R(\ell) = \ell + 2\eta(1 - b)(1 - \sigma(\ell))$ and $M(\ell) = \ell + 2\eta b\,
\sigma(\ell)$, and $\ell_{t+1} = R(\ell_t)$ if $\omega_t$ is right and $\ell_{t+1} = M(\ell_t)$ if
it is wrong. These are the $\ell_t$.

Source: introduced here. -/
noncomputable def path (η b ℓ₀ : ℝ) (ω : ℕ → Bool) : ℕ → ℝ
  | 0 => ℓ₀
  | t + 1 => if ω t then afterRight η b (path η b ℓ₀ ω t) else afterWrong η b (path η b ℓ₀ ω t)

/-- **Wrong answers given while the wrong answer is the more likely one.** For a step $\eta$, a
baseline $b$, log-odds $\ell_0$ and outcomes $\omega_0, \omega_1, \dots$, each right or wrong, let
$\sigma(\ell) = 1/(1 + e^{-\ell})$, $R(\ell) = \ell + 2\eta(1 - b)(1 - \sigma(\ell))$ and $M(\ell) =
\ell + 2\eta b\, \sigma(\ell)$, and $\ell_{t+1} = R(\ell_t)$ if $\omega_t$ is right and
$\ell_{t+1} = M(\ell_t)$ if it is wrong. For a natural number $T$, the number of $t < T$ with
$\omega_t$ wrong and $\ell_t < 0$.

Source: introduced here. -/
noncomputable def mistakesBelow (η b ℓ₀ : ℝ) (ω : ℕ → Bool) (T : ℕ) : ℕ :=
  ((range T).filter fun t ↦ ω t = false ∧ path η b ℓ₀ ω t < 0).card

/-- **Expected number of wrong answers in $T$ attempts.** For a step $\eta$, a baseline $b$ and
log-odds $\ell$, let $\sigma(\ell) = 1/(1 + e^{-\ell})$, $R(\ell) = \ell + 2\eta(1 - b)(1 -
\sigma(\ell))$ and $M(\ell) = \ell + 2\eta b\, \sigma(\ell)$. Then $W_0(\ell) = 0$ and
$W_{T+1}(\ell) = \sigma(\ell) W_T(R(\ell)) + (1 - \sigma(\ell)) (1 + W_T(M(\ell)))$: the expected
number of wrong answers in $T$ attempts when each answer is right with the probability $\sigma$ of
the current log-odds.

Source: introduced here. -/
noncomputable def expectedMistakes (η b : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | T + 1, ℓ => sigmoid ℓ * expectedMistakes η b T (afterRight η b ℓ) +
      (1 - sigmoid ℓ) * (1 + expectedMistakes η b T (afterWrong η b ℓ))

/-- **Expected log-odds after $T$ attempts.** For a step $\eta$, a baseline $b$ and log-odds $\ell$,
let $\sigma(\ell) = 1/(1 + e^{-\ell})$, $R(\ell) = \ell + 2\eta(1 - b)(1 - \sigma(\ell))$ and
$M(\ell) = \ell + 2\eta b\, \sigma(\ell)$. Then $L_0(\ell) = \ell$ and $L_{T+1}(\ell) = \sigma(\ell)
L_T(R(\ell)) + (1 - \sigma(\ell)) L_T(M(\ell))$: the expected log-odds after $T$ attempts when each
answer is right with the probability $\sigma$ of the current log-odds.

Source: introduced here. -/
noncomputable def expectedLogOdds (η b : ℝ) : ℕ → ℝ → ℝ
  | 0, ℓ => ℓ
  | T + 1, ℓ => sigmoid ℓ * expectedLogOdds η b T (afterRight η b ℓ) +
      (1 - sigmoid ℓ) * expectedLogOdds η b T (afterWrong η b ℓ)

/-! ### One attempt -/

-- `σ(ℓ) = e^ℓ / (1 + e^ℓ)`.
private theorem sigmoid_eq (ℓ : ℝ) : sigmoid ℓ = exp ℓ / (1 + exp ℓ) := by
  rw [sigmoid_def, exp_neg]
  field_simp
  ring

/-- **With two answers, one right, and a constant baseline b, the update of the logits gives the two
updates of the log-odds; for η ≥ 0 and b in [0, 1] neither outcome decreases the odds, and the
expected change of the log-odds is 2ηp(1 − p) whatever b, where η is the step and p the probability
of the right answer.** Two answers, a right one and a wrong one, have logits $\theta_1$ and
$\theta_0$, and the policy is the softmax $\pi_\theta$ of the logits. After an answer $y$ with
reward $r(y)$, $1$ if $y$ is right and $0$ otherwise, one step of sampled policy gradient with step
$\eta$ and baseline $b$ gives the logits $\theta + \eta\,(r(y) - b)(e_y - \pi_\theta)$, where $e_y$
is the indicator of $y$. Let $\sigma(\ell) = 1/(1 + e^{-\ell})$, and for a log-odds $\ell$ let
$R(\ell) = \ell + 2\eta(1 - b)(1 - \sigma(\ell))$ and $M(\ell) = \ell + 2\eta b\, \sigma(\ell)$.

1. The probability of the right answer is $\sigma(\theta_1 - \theta_0)$.
2. After a right answer the difference of the logits is $R(\theta_1 - \theta_0)$.
3. After a wrong answer the difference of the logits is $M(\theta_1 - \theta_0)$.
4. If $\eta \ge 0$ and $0 \le b \le 1$: $\ell \le R(\ell)$ and $\ell \le M(\ell)$ for every $\ell$.
5. For every $\ell$, with $p = \sigma(\ell)$: $p\,(R(\ell) - \ell) + (1 - p)(M(\ell) - \ell) =
   2\eta\, p\,(1 - p)$.

Source: item 5 follows from the fact that the mean of the update of the gradient-bandit algorithm is
the step times the gradient of the expected reward, for every baseline that does not depend on the
answer, shown in R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction* (not read;
unverified), applied to the difference of the two logits (not formalized). That sampled policy
gradient on a softmax policy over the actions of a bandit, with a constant step, converges to an
optimal policy is the subject of J. Mei, Z. Zhong, B. Dai, A. Agarwal, Cs. Szepesvári and D.
Schuurmans, *Stochastic Gradient Succeeds for Bandits*, ICML 2023 (not read; unverified). Derived
here: items 1 to 4, with their proofs. -/
theorem logitStep_spec (η b : ℝ) (θ : Fin 2 → ℝ) :
    softmax θ 1 = sigmoid (θ 1 - θ 0) ∧
    logitStep η b 1 θ 1 - logitStep η b 1 θ 0 = afterRight η b (θ 1 - θ 0) ∧
    logitStep η b 0 θ 1 - logitStep η b 0 θ 0 = afterWrong η b (θ 1 - θ 0) ∧
    (0 ≤ η → 0 ≤ b → b ≤ 1 → ∀ ℓ, ℓ ≤ afterRight η b ℓ ∧ ℓ ≤ afterWrong η b ℓ) ∧
    ∀ ℓ, sigmoid ℓ * (afterRight η b ℓ - ℓ) + (1 - sigmoid ℓ) * (afterWrong η b ℓ - ℓ) =
      2 * η * sigmoid ℓ * (1 - sigmoid ℓ) := by
  have hθ : θ = ![θ 0, θ 1] := by funext i; fin_cases i <;> rfl
  have h1 : softmax θ 1 = sigmoid (θ 1 - θ 0) := by rw [hθ, softmax_pair]; rfl
  have h0 : softmax θ 0 = 1 - sigmoid (θ 1 - θ 0) := by
    rw [← h1, ← sum_softmax θ, Fin.sum_univ_two]; ring
  refine ⟨h1, ?_, ?_, fun hη hb0 hb1 ℓ ↦ ⟨?_, ?_⟩, fun ℓ ↦ ?_⟩
  · simp only [logitStep, afterRight, h1, h0, ↓reduceIte, Fin.isValue]
    norm_num
    ring
  · simp only [logitStep, afterWrong, h1, h0, ↓reduceIte, Fin.isValue]
    norm_num
    ring
  · have := sigmoid_le_one ℓ
    simp only [afterRight]
    have : 0 ≤ 2 * η * (1 - b) * (1 - sigmoid ℓ) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · have := sigmoid_nonneg ℓ
    simp only [afterWrong]
    have : 0 ≤ 2 * η * b * sigmoid ℓ := by positivity
    linarith
  · simp only [afterRight, afterWrong]
    ring

/-! ### Mistakes needed -/

-- A count along time: if a potential `Φ` never increases, drops by `δ > 0` at the counted times,
-- and exceeds `c` at the counted times, then either nothing is counted or the count minus one
-- times `δ` is below `Φ 0 - c`.
private theorem count_le_of_potential (count : ℕ → Prop) [DecidablePred count] (Φ : ℕ → ℝ)
    {δ c : ℝ} (hmono : ∀ t, Φ (t + 1) ≤ Φ t) (hdec : ∀ t, count t → Φ (t + 1) ≤ Φ t - δ)
    (hc : ∀ t, count t → c < Φ t) (T : ℕ) :
    ((range T).filter count).card = 0 ∨
      (((range T).filter count).card - 1 : ℝ) * δ < Φ 0 - c := by
  -- The potential after `T` steps.
  have hP : ∀ T, Φ T ≤ Φ 0 - δ * ((range T).filter count).card := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [range_add_one, filter_insert]
      split_ifs with h
      · rw [card_insert_of_notMem (by simp)]
        push_cast
        linarith [hdec T h]
      · linarith [hmono T]
  induction T with
  | zero => left; simp
  | succ T ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · right
      rw [card_insert_of_notMem (by simp)]
      push_cast
      have := hP T
      have := hc T h
      linarith
    · exact ih

-- A wrong answer lowers the inverse odds `e^{-ℓ}` by at least `2ηb / (1 + x + 2ηb x)`, `x = e^ℓ`.
private theorem exp_neg_afterWrong_le {η b : ℝ} (hηb : 0 ≤ η * b) (ℓ : ℝ) :
    exp (-afterWrong η b ℓ) ≤ exp (-ℓ) - 2 * (η * b) / (1 + exp ℓ + 2 * (η * b) * exp ℓ) := by
  set x := exp ℓ with hx
  have hxpos : 0 < x := exp_pos ℓ
  set v := 2 * (η * b) * sigmoid ℓ with hv
  have hσ : sigmoid ℓ = x / (1 + x) := sigmoid_eq ℓ
  have hv0 : 0 ≤ v := by rw [hv]; have := sigmoid_nonneg ℓ; positivity
  -- `e^{-v} ≤ 1 / (1 + v)`.
  have hexp : exp (-v) ≤ 1 / (1 + v) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp v])
  have e1 : exp (-afterWrong η b ℓ) = exp (-ℓ) * exp (-v) := by
    rw [← exp_add]; congr 1; simp only [afterWrong, hv]; ring
  have hxinv : exp (-ℓ) = 1 / x := by rw [exp_neg, one_div]
  rw [e1, hxinv]
  have : 1 / x * exp (-v) ≤ 1 / x * (1 / (1 + v)) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have hD : 0 < 1 + x + 2 * (η * b) * x := by positivity
  have e2 : 1 / x * (1 / (1 + v)) = 1 / x - 2 * (η * b) / (1 + x + 2 * (η * b) * x) := by
    rw [hv, hσ]
    have h1 : 1 + 2 * (η * b) * (x / (1 + x)) = (1 + x + 2 * (η * b) * x) / (1 + x) := by
      field_simp
    rw [h1, one_div_div, div_sub_div _ _ hxpos.ne' hD.ne', div_mul_div_comm, one_mul]
    congr 1; ring
  linarith

/-- **With two answers, one right, a constant baseline b in (0, 1], a step η > 0 and odds x₀ of the
right answer at the start, the number of wrong answers given while the wrong answer is the more
likely one is at most ⌈(1/x₀ − 1)(1 + 1/(ηb))⌉, whatever the outcomes, and at most 2/(ηb x₀) +
log(ηb) + 2 when ηb ≥ 1.** Two answers, a right one and a wrong one, have logits $\theta_1$ and
$\theta_0$; the policy gives the right answer the probability $p = \sigma(\ell) = 1/(1 +
e^{-\ell})$, where $\ell = \theta_1 - \theta_0$ is the log-odds and $x = e^\ell$ the odds of the
right answer. One step of sampled policy gradient with step $\eta$ and constant baseline $b$ changes
the log-odds to $\ell + 2\eta(1 - b)(1 - p)$ after a right answer and to $\ell + 2\eta b p$ after a
wrong one. Let $\eta > 0$ and $0 < b \le 1$. Start from the log-odds $\ell_0$, with odds $x_0 =
e^{\ell_0}$, and let any sequence of outcomes, right or wrong, determine the log-odds $\ell_t$
before the attempt $t$. Let $N$ be the number of attempts $t < T$ with a wrong answer and $\ell_t <
0$, that is, with odds below $1$.

1. $N \le \lceil (1/x_0 - 1)(1 + 1/(\eta b)) \rceil$, where $\lceil y \rceil$ is the least natural
   number at least $y$.
2. If $\eta b \ge 1$: $N \le 2/(\eta b x_0) + \log(\eta b) + 2$.

Source: derived here. That sampled policy gradient on a softmax policy over the actions of a bandit,
with a constant step, converges to an optimal policy is the subject of J. Mei, Z. Zhong, B. Dai, A.
Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic Gradient Succeeds for Bandits*, ICML 2023
(not read; unverified). -/
theorem mistakesBelow_le {η b : ℝ} (hη : 0 < η) (hb0 : 0 < b) (hb1 : b ≤ 1) (ℓ₀ : ℝ)
    (ω : ℕ → Bool) (T : ℕ) :
    mistakesBelow η b ℓ₀ ω T ≤ ⌈(exp (-ℓ₀) - 1) * (1 + 1 / (η * b))⌉₊ ∧
    (1 ≤ η * b → (mistakesBelow η b ℓ₀ ω T : ℝ) ≤ 2 / (η * b) * exp (-ℓ₀) + log (η * b) + 2) := by
  classical
  set ℓ := path η b ℓ₀ ω with hℓ
  have hηb : 0 < η * b := mul_pos hη hb0
  -- The log-odds never decrease.
  have hstep : ∀ t, ℓ (t + 1) = if ω t then afterRight η b (ℓ t) else afterWrong η b (ℓ t) :=
    fun t ↦ rfl
  have hmono : ∀ t, ℓ t ≤ ℓ (t + 1) := by
    intro t
    have h := (logitStep_spec η b (fun _ ↦ 0)).2.2.2.1 hη.le hb0.le hb1 (ℓ t)
    rw [hstep]
    split_ifs
    · exact h.1
    · exact h.2
  have hmono' : ∀ t, exp (-ℓ (t + 1)) ≤ exp (-ℓ t) := fun t ↦ exp_le_exp.2 (by linarith [hmono t])
  -- A counted mistake.
  have hwrong : ∀ t, ω t = false → ℓ (t + 1) = afterWrong η b (ℓ t) := fun t h ↦ by
    rw [hstep]; simp [h]
  refine ⟨?_, fun h1 ↦ ?_⟩
  · -- Each counted mistake lowers `1/x` by `δ = ηb / (1 + ηb)`, and `1/x > 1` there.
    set δ := η * b / (1 + η * b)
    have hdec : ∀ t, (ω t = false ∧ ℓ t < 0) → exp (-ℓ (t + 1)) ≤ exp (-ℓ t) - δ := by
      rintro t ⟨hw, hneg⟩
      rw [hwrong t hw]
      refine (exp_neg_afterWrong_le hηb.le (ℓ t)).trans ?_
      have hx1 : exp (ℓ t) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 hneg.le
      have hxpos := exp_pos (ℓ t)
      have : δ ≤ 2 * (η * b) / (1 + exp (ℓ t) + 2 * (η * b) * exp (ℓ t)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : 1 + exp (ℓ t) + 2 * (η * b) * exp (ℓ t) ≤ 2 + 2 * (η * b) := by nlinarith
        have := mul_le_mul_of_nonneg_left h2 hηb.le
        nlinarith
      linarith
    have hc : ∀ t, (ω t = false ∧ ℓ t < 0) → 1 < exp (-ℓ t) := fun t h ↦
      one_lt_exp_iff.2 (by linarith [h.2])
    rcases count_le_of_potential (fun t ↦ ω t = false ∧ ℓ t < 0) (fun t ↦ exp (-ℓ t)) hmono'
        hdec hc T with h0 | hlt
    · simp only [mistakesBelow]; rw [← hℓ, h0]; exact Nat.zero_le _
    · simp only [mistakesBelow]
      rw [← hℓ]
      have hδ : 0 < δ := by positivity
      have e : (exp (-ℓ₀) - 1) * (1 + 1 / (η * b)) = (exp (-ℓ₀) - 1) / δ := by
        simp only [δ]; field_simp; ring
      rw [e]
      have h2 : (((range T).filter fun t ↦ ω t = false ∧ ℓ t < 0).card : ℝ) - 1 <
          (exp (-ℓ₀) - 1) / δ := by
        rw [lt_div_iff₀ hδ]
        exact hlt
      have h3 := Nat.le_ceil ((exp (-ℓ₀) - 1) / δ)
      have : (((range T).filter fun t ↦ ω t = false ∧ ℓ t < 0).card : ℝ) <
          ⌈(exp (-ℓ₀) - 1) / δ⌉₊ + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  · -- Split the counted mistakes at the odds `1 / (ηb)`.
    set L := log (η * b)
    have hL : 0 ≤ L := log_nonneg h1
    set A : ℕ → Prop := fun t ↦ (ω t = false ∧ ℓ t < 0) ∧ ℓ t < -L
    set B : ℕ → Prop := fun t ↦ (ω t = false ∧ ℓ t < 0) ∧ ¬ ℓ t < -L
    have hsplit : (mistakesBelow η b ℓ₀ ω T : ℝ) =
        ((range T).filter A).card + ((range T).filter B).card := by
      have hM : mistakesBelow η b ℓ₀ ω T =
          ((range T).filter fun t ↦ ω t = false ∧ ℓ t < 0).card := rfl
      have := card_filter_add_card_filter_not
        (s := (range T).filter fun t ↦ ω t = false ∧ ℓ t < 0) (fun t ↦ ℓ t < -L)
      rw [filter_filter, filter_filter] at this
      rw [hM, ← this]
      push_cast; rfl
    -- Below `1 / (ηb)`: each mistake lowers `1/x` by `ηb / 2`, and `1/x > ηb` there.
    have hdecA : ∀ t, A t → exp (-ℓ (t + 1)) ≤ exp (-ℓ t) - η * b / 2 := by
      rintro t ⟨⟨hw, -⟩, hlow⟩
      rw [hwrong t hw]
      refine (exp_neg_afterWrong_le hηb.le (ℓ t)).trans ?_
      have hx : exp (ℓ t) * (η * b) ≤ 1 := by
        have : exp (ℓ t) ≤ exp (-L) := exp_le_exp.2 hlow.le
        rw [exp_neg, exp_log hηb] at this
        calc exp (ℓ t) * (η * b) ≤ (η * b)⁻¹ * (η * b) := mul_le_mul_of_nonneg_right this hηb.le
          _ = 1 := inv_mul_cancel₀ hηb.ne'
      have hxpos := exp_pos (ℓ t)
      have : η * b / 2 ≤ 2 * (η * b) / (1 + exp (ℓ t) + 2 * (η * b) * exp (ℓ t)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have : exp (ℓ t) ≤ 1 := by nlinarith
        nlinarith
      linarith
    have hcA : ∀ t, A t → η * b < exp (-ℓ t) := by
      rintro t ⟨-, hlow⟩
      rw [← exp_log hηb]; exact exp_lt_exp.2 (by linarith)
    -- Between `1 / (ηb)` and `1`: each mistake raises the log-odds by at least `1`.
    have hdecB : ∀ t, B t → min (-ℓ (t + 1)) L ≤ min (-ℓ t) L - 1 := by
      rintro t ⟨⟨hw, -⟩, hhigh⟩
      push Not at hhigh
      rw [hwrong t hw]
      have hσ : 1 ≤ 2 * (η * b) * sigmoid (ℓ t) := by
        rw [sigmoid_eq]
        have hx : 1 ≤ exp (ℓ t) * (η * b) := by
          have : exp (-L) ≤ exp (ℓ t) := exp_le_exp.2 hhigh
          rw [exp_neg, exp_log hηb] at this
          calc (1 : ℝ) = (η * b)⁻¹ * (η * b) := (inv_mul_cancel₀ hηb.ne').symm
            _ ≤ exp (ℓ t) * (η * b) := mul_le_mul_of_nonneg_right this hηb.le
        have hxpos := exp_pos (ℓ t)
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith
      have : afterWrong η b (ℓ t) ≥ ℓ t + 1 := by simp only [afterWrong]; nlinarith
      have hmin : min (-ℓ t) L = -ℓ t := min_eq_left (by linarith)
      rw [hmin]
      exact (min_le_left _ _).trans (by linarith)
    have hmonoB : ∀ t, min (-ℓ (t + 1)) L ≤ min (-ℓ t) L := fun t ↦
      min_le_min_right _ (by linarith [hmono t])
    have hcB : ∀ t, B t → 0 < min (-ℓ t) L := by
      rintro t ⟨⟨-, hneg⟩, hhigh⟩
      push Not at hhigh
      rw [min_eq_left (by linarith)]; linarith
    have hA := count_le_of_potential A (fun t ↦ exp (-ℓ t)) hmono' hdecA hcA T
    have hB := count_le_of_potential B (fun t ↦ min (-ℓ t) L) hmonoB hdecB hcB T
    have hAle : (((range T).filter A).card : ℝ) ≤ 2 / (η * b) * exp (-ℓ₀) + 1 := by
      rcases hA with h0 | hlt
      · rw [h0]; push_cast; positivity
      · have : (((range T).filter A).card - 1 : ℝ) < exp (-ℓ₀) / (η * b / 2) := by
          rw [lt_div_iff₀ (by positivity)]
          have := exp_pos (-ℓ₀)
          simp only [hℓ, path] at hlt
          nlinarith
        have e : exp (-ℓ₀) / (η * b / 2) = 2 / (η * b) * exp (-ℓ₀) := by field_simp
        linarith
    have hBle : (((range T).filter B).card : ℝ) ≤ L + 1 := by
      rcases hB with h0 | hlt
      · rw [h0]; push_cast; linarith
      · have : min (-ℓ 0) L ≤ L := min_le_right _ _
        linarith
    rw [hsplit]
    linarith

/-! ### After the odds reach 1 -/

-- The expected odds after `T` attempts from the log-odds `ℓ`.
private noncomputable def expectedOdds (η b : ℝ) : ℕ → ℝ → ℝ
  | 0, ℓ => exp ℓ
  | T + 1, ℓ => sigmoid ℓ * expectedOdds η b T (afterRight η b ℓ) +
      (1 - sigmoid ℓ) * expectedOdds η b T (afterWrong η b ℓ)

-- The expected odds are positive.
private theorem expectedOdds_pos (η b : ℝ) : ∀ T ℓ, 0 < expectedOdds η b T ℓ := by
  intro T
  induction T with
  | zero => intro ℓ; exact exp_pos ℓ
  | succ T ih =>
    intro ℓ
    have h1 := sigmoid_pos ℓ
    have h2 : 0 < 1 - sigmoid ℓ := by linarith [sigmoid_lt_one ℓ]
    simp only [expectedOdds]
    have := ih (afterRight η b ℓ)
    have := ih (afterWrong η b ℓ)
    positivity

-- One attempt raises the expected odds by at most `C = 2η(1 - b)e^{2η(1 - b)} + e^{2ηb} - 1`.
private theorem expected_exp_step {η b : ℝ} (hη : 0 ≤ η) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ℓ : ℝ) :
    sigmoid ℓ * exp (afterRight η b ℓ) + (1 - sigmoid ℓ) * exp (afterWrong η b ℓ) ≤
      exp ℓ + (2 * η * (1 - b) * exp (2 * η * (1 - b)) + exp (2 * η * b) - 1) := by
  set p := sigmoid ℓ with hp
  set x := exp ℓ with hx
  set α := 2 * η * (1 - b) with hα
  set γ := 2 * η * b with hγ
  have hα0 : 0 ≤ α := mul_nonneg (by positivity) (by linarith)
  have hγ0 : 0 ≤ γ := by positivity
  have hp0 : 0 ≤ p := sigmoid_nonneg ℓ
  have hp1 : p ≤ 1 := sigmoid_le_one ℓ
  have hxpos : 0 < x := exp_pos ℓ
  -- `x (1 - p) = p`.
  have hxp : x * (1 - p) = p := by
    rw [hp, sigmoid_eq, hx]; field_simp; ring
  have eR : exp (afterRight η b ℓ) = x * exp (α * (1 - p)) := by
    rw [hx, ← exp_add]; rfl
  have eW : exp (afterWrong η b ℓ) = x * exp (γ * p) := by
    rw [hx, ← exp_add]; rfl
  rw [eR, eW]
  -- `e^u - 1 ≤ u e^u` for `u ≥ 0`.
  have hu : ∀ u : ℝ, 0 ≤ u → exp u - 1 ≤ u * exp u := by
    intro u _
    have h := add_one_le_exp (-u)
    have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos u]
  have h1 : p * (x * exp (α * (1 - p))) - p * x ≤ α * exp α := by
    have hu1 := hu (α * (1 - p)) (by nlinarith)
    have hle : exp (α * (1 - p)) ≤ exp α := exp_le_exp.2 (by nlinarith)
    calc p * (x * exp (α * (1 - p))) - p * x = p * x * (exp (α * (1 - p)) - 1) := by ring
      _ ≤ p * x * (α * (1 - p) * exp (α * (1 - p))) :=
          mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ = α * p * (x * (1 - p)) * exp (α * (1 - p)) := by ring
      _ = α * p ^ 2 * exp (α * (1 - p)) := by rw [hxp]; ring
      _ ≤ α * 1 * exp α := by
          gcongr
          nlinarith
      _ = α * exp α := by ring
  have h2 : (1 - p) * (x * exp (γ * p)) - (1 - p) * x ≤ exp γ - 1 := by
    have hle : exp (γ * p) ≤ exp γ := exp_le_exp.2 (by nlinarith)
    have hge : 1 ≤ exp (γ * p) := one_le_exp (by positivity)
    calc (1 - p) * (x * exp (γ * p)) - (1 - p) * x = x * (1 - p) * (exp (γ * p) - 1) := by
          ring
      _ = p * (exp (γ * p) - 1) := by rw [hxp]
      _ ≤ 1 * (exp γ - 1) := mul_le_mul hp1 (by linarith) (by linarith) zero_le_one
      _ = exp γ - 1 := by ring
  nlinarith

/-- **With two answers, one right, a constant baseline b in [0, 1] and a step η > 0, from odds x₀ ≥
1 of the right answer the expected number of wrong answers in T attempts is at most (1/η) log(1 + C
T/x₀), where C = 2η(1 − b)e^{2η(1 − b)} + e^{2ηb} − 1: it grows at most logarithmically with T.**
Two answers, a right one and a wrong one, have logits $\theta_1$ and $\theta_0$; the policy gives
the right answer the probability $p = \sigma(\ell) = 1/(1 + e^{-\ell})$, where $\ell = \theta_1 -
\theta_0$ is the log-odds and $x = e^\ell$ the odds of the right answer. One step of sampled policy
gradient with step $\eta$ and constant baseline $b$ changes the log-odds to $\ell + 2\eta(1 - b)(1 -
p)$ after a right answer and to $\ell + 2\eta b p$ after a wrong one. Let $\eta > 0$ and $0 \le b
\le 1$, and let the answers be sampled from the policy. From the log-odds $\ell_0 \ge 0$, with odds
$x_0 = e^{\ell_0} \ge 1$, let $W_T$ be the expected number of wrong answers in $T$ attempts and
$L_T$ the expected log-odds after them, and let $C = 2\eta(1 - b)e^{2\eta(1 - b)} + e^{2\eta b} -
1$.

1. $W_T \le (L_T - \ell_0)/\eta$.
2. $W_T \le \frac{1}{\eta}\log\bigl(1 + C\,T/x_0\bigr)$.

Source: derived here. That sampled policy gradient on a softmax policy over the actions of a bandit,
with a constant step, converges to an optimal policy is the subject of J. Mei, Z. Zhong, B. Dai, A.
Agarwal, Cs. Szepesvári and D. Schuurmans, *Stochastic Gradient Succeeds for Bandits*, ICML 2023
(not read; unverified). -/
theorem expectedMistakes_le {η b : ℝ} (hη : 0 < η) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {ℓ₀ : ℝ}
    (hℓ₀ : 0 ≤ ℓ₀) (T : ℕ) :
    expectedMistakes η b T ℓ₀ ≤ (expectedLogOdds η b T ℓ₀ - ℓ₀) / η ∧
    expectedMistakes η b T ℓ₀ ≤ 1 / η * log (1 +
      (2 * η * (1 - b) * exp (2 * η * (1 - b)) + exp (2 * η * b) - 1) * T * exp (-ℓ₀)) := by
  set C := 2 * η * (1 - b) * exp (2 * η * (1 - b)) + exp (2 * η * b) - 1 with hC
  have hmono := (logitStep_spec η b (fun _ ↦ 0)).2.2.2.1 hη.le hb0 hb1
  have hmean := (logitStep_spec η b (fun _ ↦ 0)).2.2.2.2
  -- The mistakes are bounded by the expected progress of the log-odds.
  have part1 : ∀ T ℓ, 0 ≤ ℓ → expectedMistakes η b T ℓ ≤ (expectedLogOdds η b T ℓ - ℓ) / η := by
    intro T
    induction T with
    | zero => intro ℓ _; simp [expectedMistakes, expectedLogOdds]
    | succ T ih =>
      intro ℓ hℓ
      have hR := ih _ (hℓ.trans (hmono ℓ).1)
      have hW := ih _ (hℓ.trans (hmono ℓ).2)
      have hσ : 1 / 2 ≤ sigmoid ℓ := by
        have := sigmoid_le hℓ; rw [sigmoid_zero] at this; linarith
      have hσ1 : sigmoid ℓ ≤ 1 := sigmoid_le_one ℓ
      have hm := hmean ℓ
      simp only [expectedMistakes, expectedLogOdds]
      rw [le_div_iff₀ hη] at hR hW ⊢
      have h1 := mul_le_mul_of_nonneg_left hR (sigmoid_nonneg ℓ)
      have h2 := mul_le_mul_of_nonneg_left hW (sub_nonneg.2 hσ1)
      have h3 : 0 ≤ (1 - sigmoid ℓ) * η * (2 * sigmoid ℓ - 1) :=
        mul_nonneg (mul_nonneg (sub_nonneg.2 hσ1) hη.le) (by linarith)
      nlinarith
  -- The expected odds grow by at most `C` per attempt.
  have hX : ∀ T ℓ, expectedOdds η b T ℓ ≤ exp ℓ + C * T := by
    intro T
    induction T with
    | zero => intro ℓ; simp [expectedOdds]
    | succ T ih =>
      intro ℓ
      simp only [expectedOdds]
      have h1 := mul_le_mul_of_nonneg_left (ih (afterRight η b ℓ)) (sigmoid_nonneg ℓ)
      have h2 := mul_le_mul_of_nonneg_left (ih (afterWrong η b ℓ))
        (sub_nonneg.2 (sigmoid_le_one ℓ))
      have h3 := expected_exp_step hη.le hb0 hb1 ℓ
      push_cast
      nlinarith
  -- The expected log-odds are at most the log of the expected odds.
  have hJ : ∀ T ℓ, expectedLogOdds η b T ℓ ≤ log (expectedOdds η b T ℓ) := by
    intro T
    induction T with
    | zero => intro ℓ; simp [expectedLogOdds, expectedOdds]
    | succ T ih =>
      intro ℓ
      simp only [expectedLogOdds, expectedOdds]
      have hR := expectedOdds_pos η b T (afterRight η b ℓ)
      have hW := expectedOdds_pos η b T (afterWrong η b ℓ)
      have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hR) (Set.mem_Ioi.2 hW)
        (sigmoid_nonneg ℓ) (sub_nonneg.2 (sigmoid_le_one ℓ)) (by ring)
      simp only [smul_eq_mul] at hc
      have h1 := mul_le_mul_of_nonneg_left (ih (afterRight η b ℓ)) (sigmoid_nonneg ℓ)
      have h2 := mul_le_mul_of_nonneg_left (ih (afterWrong η b ℓ))
        (sub_nonneg.2 (sigmoid_le_one ℓ))
      linarith
  refine ⟨part1 T ℓ₀ hℓ₀, (part1 T ℓ₀ hℓ₀).trans ?_⟩
  have hXpos := expectedOdds_pos η b T ℓ₀
  have h1 : expectedLogOdds η b T ℓ₀ - ℓ₀ ≤ log (1 + C * T * exp (-ℓ₀)) := by
    have e : 1 + C * T * exp (-ℓ₀) = (exp ℓ₀ + C * T) / exp ℓ₀ := by
      rw [exp_neg]; field_simp
    have hpos : 0 < exp ℓ₀ + C * T := hXpos.trans_le (hX T ℓ₀)
    rw [e, log_div hpos.ne' (exp_pos _).ne', log_exp]
    have := log_le_log hXpos (hX T ℓ₀)
    linarith [hJ T ℓ₀]
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Cslib.MachineLearning.VerifiableRewards.LearningFromMistakes
