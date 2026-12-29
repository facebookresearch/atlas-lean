/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import CSLibExt.MachineLearning.GroupRelativeAdvantage
import Mathlib.Algebra.Order.Chebyshev

/-!
# Batch-mean policy-gradient steps for binary rewards: success rates and bounds on failure odds

A model answers one problem: of a finite set of answers, those in $R$ are right, and a checker
without errors gives the reward $1$ to a right answer and $0$ to a wrong one. The policy is a
tabular softmax, with one logit per answer. A batch of $n$ answers is sampled, the rewards are
centered by the mean of the batch, and the policy takes one step of policy gradient: the advantages
are those of group-relative policy optimization, divided or not by the standard deviation of the
batch. Let $J$ be the success rate of the policy and $U = (1 - J) / J$ its failure odds.

## Results

* `centered_step`: for every batch, whatever its source, and every step size $\eta \ge 0$ and factor
  $m \ge 0$, the step does not lower the success rate; a batch of one kind gives no update, and a
  batch with a right and a wrong answer strictly raises the success rate when $\eta m > 0$. The
  terms proportional to $\pi_\theta(y)$ cancel because the centered rewards sum to zero, and the
  regularized group-relative factor $m = 1 / \sqrt{s^2 + \varepsilon}$ is at least $1$ on batches of
  both kinds when $0 \le \varepsilon \le 3/4$.
* `own_answers_upper`: with batches of $n \ge 2$ independent answers of the current policy, $R$ not
  empty, $\eta \ge 0$, and $m \ge 0$ with $m \ge 1$ on batches of both kinds, the expected failure
  odds after $T$ steps are at most $U_0 / (1 + c T U_0)$ with
  $c = (1 - e^{-\eta / n^2}) J_0^2 / |R|$, and so is the expected failure rate.
* `own_answers_lower`: with batches of $n$ independent answers of the current policy, $\eta \ge 0$,
  and $m\, \bar r (1 - \bar r) \le 1/2$ for every batch ($m = 1$, or the normalization with
  $\varepsilon \ge 0$), the expected failure odds are at least $U_0 / (1 + n (e^{\eta} - 1) T U_0)$:
  with both right and wrong answers, $n \ge 2$, fixed $\eta > 0$ and a factor satisfying both the
  upper and lower bound conditions, they are of order $1/T$.
* `stored_answers_upper`: with batches of $n$ independent answers of a fixed law, $\eta \ge 0$,
  $m \ge 0$ with $m \ge 1$ on batches of both kinds, and a right answer $a$, the expected failure
  odds are at most $((1 - J_0) / \pi_{\theta_0}(a)) (1 - q (1 - e^{-\eta / n^2}))^T$, where $q$ is
  the probability that a batch contains $a$ and a wrong answer.
* `stored_failure_upper`: with batches made of one fixed wrong answer and $n - 1 \ge 1$ independent
  answers of the current policy, $R$ not empty, $\eta \ge 0$, and $m \ge 0$ with $m \ge 1$ on
  batches of both kinds, the expected failure odds are at most
  $U_0 (1 - (1 - e^{-\eta / n^2}) J_0 / |R|)^T$.

With both right and wrong answers, $n \ge 2$, fixed $\eta > 0$ and the factor conditions of both
own-answer bounds, the expected failure odds are of order $1/T$ with independent policy draws.
Replacing the first draw by a fixed wrong answer gives an update whenever another answer is right
and yields a geometric upper bound.

That no step lowers the success rate rests on the setting: rewards $0$ and $1$, a checker without
errors, one problem, and one logit per answer. With real-valued rewards, an imperfect checker or
shared parameters nothing of the kind is claimed here.

## Implementation notes

The answers form a finite type `Y`, the right answers a finset `R`, and a batch is `b : Fin n → Y`.
`successRate R θ` and `failureOdds R θ` are $J$ and $U$, `centered R b i` is the centered reward of
the `i`-th answer, `pgStep η θ b A` is the step with advantages `A`, and `centeredStep R η m θ b`
the step with the advantages `m b * centered R b i`. `expectAfter w step f T θ` is the expected
value of `f` after `T` steps, the batch of each step having the weight `w θ b`: `policyWeight` for
answers of the policy, `fun _ b => ∏ i, μ (b i)` for a fixed law, `storedFailureWeight z` for a
stored wrong answer and answers of the policy.

Proof ideas. The step moves the logit of $y$ by $\frac{\eta m}{n}$ times the number of copies of $y$
in the batch times $r(y) - \bar r$. For $\eta,m \ge 0$, right logits do not decrease and wrong
logits do not increase; if the batch contains a wrong answer and $m \ge 1$, a sampled right logit
rises by at least $\eta / n^2$. For the policy's own answers, the first answer is right and the
second wrong with probability $J (1 - J)$, and the Cauchy–Schwarz inequality on $R$ gives
$\mathbb{E} U' \le U - (1 - e^{-\eta / n^2}) (1 - J)^2 / |R|$; the bound $U_0 / (1 + c T U_0)$ then
follows by induction with the tangents of $u \mapsto u / (1 + c T u)$. For the lower bound, a right
logit increases by at most $\eta / 2$ and a wrong logit decreases by at most $\eta / 2$. A batch has
a wrong answer with probability at most $n (1 - J)$, giving $\mathbb{E}[1 / U'] \le 1 / U + n
(e^{\eta} - 1)$ when both kinds of answers exist; the proof uses the tangents of $x \mapsto 1 / (x +
a)$. For a fixed law the potential $W / e^{\theta(a)}$, with $W$ the sum of $e^{\theta}$ over the
wrong answers, is at least $U$ and is multiplied by at most $e^{-\eta / n^2}$ on the batches that
contain $a$ and a wrong answer. With a stored wrong answer, every batch whose second answer is right
has both kinds, and the Cauchy–Schwarz step gives $\mathbb{E} U' \le U (1 - (1 - e^{-\eta / n^2}) J
/ |R|)$, while $J$ does not decrease.

## References

* Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo,
  *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint,
  2024 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.CenteredBatchUpdates

open Finset Real
open MathlibExt.Probability.FiniteProbability (sampleMean sampleVar sampleMean_eq_sum_div
  sum_pi_prod_eq_one expectation_pi_eval expectation_pi_eval_mul_eval)
open Cslib.MachineLearning.GroupRelativeAdvantage (groupAdvantage sum_groupAdvantage)

variable {Y : Type*} {n : ℕ}

/-! ### Definitions -/

section Defs

variable [DecidableEq Y]

/-- **Reward of an answer checked without errors.** Let $Y$ be a set of answers and $R \subseteq Y$
a finite set of right answers. The reward of $y \in Y$ is $r(y) = 1$ if $y \in R$ and $r(y) = 0$
otherwise.

Source: introduced here as notation. -/
def reward (R : Finset Y) (y : Y) : ℝ := if y ∈ R then 1 else 0

/-- **Reward of an answer of a batch, centered by the mean of the batch.** Let $Y$ be a set of
answers, $R \subseteq Y$ a finite set of right answers, $b_1, \dots, b_n$ a batch of answers, and
$r(y) = 1$ for $y \in R$, $r(y) = 0$ otherwise, with the mean $\bar r = \frac1n \sum_j r(b_j)$ of
the batch, read as $0$ for $n = 0$. The centered reward of the $i$-th answer is $r(b_i) - \bar r$.

Source: the numerator of the group-relative advantage in Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song,
X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of
Mathematical Reasoning in Open Language Models*, preprint, 2024 (not read; unverified), specialized
to binary rewards. -/
noncomputable def centered (R : Finset Y) (b : Fin n → Y) (i : Fin n) : ℝ :=
  reward R (b i) - sampleMean fun j => reward R (b j)

variable [Fintype Y]

/-- **Success rate of a softmax policy.** Let $Y$ be a finite set of answers, $R \subseteq Y$ the
right ones, and $\theta$ real logits on $Y$, with the softmax policy $\pi_\theta(y) = e^{\theta(y)}
/ \sum_{y'} e^{\theta(y')}$. The success rate is $J(\theta) = \sum_{y \in R} \pi_\theta(y)$.

Source: introduced here as notation. -/
noncomputable def successRate (R : Finset Y) (θ : Y → ℝ) : ℝ := ∑ y ∈ R, softmax θ y

/-- **Failure odds of a softmax policy.** Let $Y$ be a finite set of answers, $R \subseteq Y$ the
right ones, and $\theta$ real logits on $Y$, with the softmax policy $\pi_\theta(y) = e^{\theta(y)}
/ \sum_{y'} e^{\theta(y')}$. With the success rate $J(\theta) = \sum_{y \in R} \pi_\theta(y)$, the
failure odds are $U(\theta) = (1 - J(\theta)) / J(\theta)$, read as $0$ when $J(\theta) = 0$.

Source: introduced here as notation. -/
noncomputable def failureOdds (R : Finset Y) (θ : Y → ℝ) : ℝ :=
  (1 - successRate R θ) / successRate R θ

/-- **One step of sampled policy gradient for a tabular softmax policy.** Let $Y$ be a finite set of
answers and $\theta$ real logits on $Y$, with the softmax policy $\pi_\theta(y) = e^{\theta(y)} /
\sum_{y'} e^{\theta(y')}$. For a real step size $\eta$, a batch $b_1, \dots, b_n$ of answers and
real advantages $A_1, \dots, A_n$, the step gives the logits $\theta'(y) = \theta(y) +
\frac{\eta}{n} \sum_i A_i \bigl(1[b_i = y] - \pi_\theta(y)\bigr)$, where $1[b_i = y] -
\pi_\theta(y)$ is the derivative of $\log \pi_\theta(b_i)$ in $\theta(y)$ and $\eta/0$ is read as
$0$.

Source: introduced here as notation. -/
noncomputable def pgStep (η : ℝ) (θ : Y → ℝ) (b : Fin n → Y) (A : Fin n → ℝ) (y : Y) : ℝ :=
  θ y + η / n * ∑ i, A i * ((if b i = y then 1 else 0) - softmax θ y)

/-- **Policy-gradient step with the batch mean as baseline.** Let $Y$ be a finite set of answers, $R
\subseteq Y$ the right ones, and $\theta$ real logits on $Y$, with the softmax policy
$\pi_\theta(y) = e^{\theta(y)} / \sum_{y'} e^{\theta(y')}$. For a real step size $\eta$, a real
function $m$ of the batches and a batch $b_1, \dots, b_n$, with $r(y) = 1$ for $y \in R$ and $0$
otherwise and the mean $\bar r = \frac1n \sum_j r(b_j)$ of the batch ($0$ for $n = 0$), the step
gives the logits $\theta'(y) = \theta(y) + \frac{\eta}{n} \sum_i m(b) (r(b_i) - \bar r)
\bigl(1[b_i = y] - \pi_\theta(y)\bigr)$, with $\eta/0$ read as $0$. The factor $m = 1$ is the plain
mean baseline, and $m = 1/\sqrt{s^2 + \varepsilon}$, with $s^2$ the variance of the rewards of the
batch, is the normalization of group-relative policy optimization.

Source: group-relative policy optimization of Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H.
Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical
Reasoning in Open Language Models*, preprint, 2024 (not read; unverified); adapted: a tabular
softmax policy, rewards $0$ and $1$, and a factor $m$ in place of the division by the standard
deviation. -/
noncomputable def centeredStep (R : Finset Y) (η : ℝ) (m : (Fin n → Y) → ℝ) (θ : Y → ℝ)
    (b : Fin n → Y) : Y → ℝ :=
  pgStep η θ b fun i => m b * centered R b i

/-- **Probability of a batch of independent answers of a softmax policy.** Let $Y$ be a finite set
of answers and $\theta$ real logits on $Y$, with the softmax policy $\pi_\theta(y) = e^{\theta(y)} /
\sum_{y'} e^{\theta(y')}$. The weight of a batch $b_1, \dots, b_n$ is $\prod_i \pi_\theta(b_i)$,
which is $1$ for $n = 0$.

Source: introduced here as notation. -/
noncomputable def policyWeight (θ : Y → ℝ) (b : Fin n → Y) : ℝ := ∏ i, softmax θ (b i)

/-- **Probability of a batch that starts with a stored answer.** Let $Y$ be a finite set of answers,
$z \in Y$, and $\theta$ real logits on $Y$, with the softmax policy $\pi_\theta(y) = e^{\theta(y)} /
\sum_{y'} e^{\theta(y')}$. For $n \ge 1$, the weight of a batch $b_1, \dots, b_n$ is $1[b_1 = z]
\prod_{i \ge 2} \pi_\theta(b_i)$: the first answer is $z$ and the others are independent answers of
the policy. For $n = 0$ the empty batch has weight $1$.

Source: introduced here as notation. -/
noncomputable def storedFailureWeight (z : Y) (θ : Y → ℝ) (b : Fin n → Y) : ℝ :=
  ∏ i : Fin n, if (i : ℕ) = 0 then (if b i = z then 1 else 0) else softmax θ (b i)

/-- **Expected value after several random steps of the logits.** Let $Y$ be a finite set of answers
and $n$ a natural number. For a real weight $w(\theta, b)$ of the batches $b \in Y^n$ given real
logits $\theta$ on $Y$, a step $s$ that maps logits and a batch to logits, and a real function $f$
of the logits, let $E_0 f(\theta) = f(\theta)$ and $E_{T+1} f(\theta) = \sum_b w(\theta, b)\, E_T
f(s(\theta, b))$. When $w(\theta, \cdot)$ is a probability law for every $\theta$, $E_T f(\theta)$
is the expected value of $f$ after $T$ steps from $\theta$, each with a new batch drawn given the
current logits.

Source: introduced here as notation. -/
noncomputable def expectAfter (w : (Y → ℝ) → (Fin n → Y) → ℝ)
    (step : (Y → ℝ) → (Fin n → Y) → Y → ℝ) (f : (Y → ℝ) → ℝ) : ℕ → (Y → ℝ) → ℝ
  | 0, θ => f θ
  | T + 1, θ => ∑ b, w θ b * expectAfter w step f T (step θ b)

end Defs

/-! ### Right and wrong answers -/

section Sums

variable {R : Finset Y}

-- The sum of `exp θ` over the right answers.
private noncomputable def sumRight (R : Finset Y) (θ : Y → ℝ) : ℝ := ∑ y ∈ R, exp (θ y)

private lemma sumRight_nonneg (θ : Y → ℝ) : 0 ≤ sumRight R θ :=
  sum_nonneg fun _ _ => (exp_pos _).le

private lemma sumRight_pos (hR : R.Nonempty) (θ : Y → ℝ) : 0 < sumRight R θ :=
  sum_pos (fun _ _ => exp_pos _) hR

private lemma sumRight_le {θ θ' : Y → ℝ} (h : ∀ y ∈ R, θ y ≤ θ' y) :
    sumRight R θ ≤ sumRight R θ' :=
  sum_le_sum fun y hy => exp_le_exp.2 (h y hy)

variable [Fintype Y] [DecidableEq Y]

-- The sum of `exp θ` over the wrong answers.
private noncomputable def sumWrong (R : Finset Y) (θ : Y → ℝ) : ℝ := ∑ y ∈ Rᶜ, exp (θ y)

private lemma sumWrong_nonneg (θ : Y → ℝ) : 0 ≤ sumWrong R θ :=
  sum_nonneg fun _ _ => (exp_pos _).le

private lemma sumWrong_pos {y : Y} (hy : y ∉ R) (θ : Y → ℝ) : 0 < sumWrong R θ :=
  sum_pos (fun _ _ => exp_pos _) ⟨y, mem_compl.2 hy⟩

private lemma sumWrong_le {θ θ' : Y → ℝ} (h : ∀ y ∉ R, θ' y ≤ θ y) :
    sumWrong R θ' ≤ sumWrong R θ :=
  sum_le_sum fun y hy => exp_le_exp.2 (h y (mem_compl.1 hy))

private lemma sum_exp_eq (θ : Y → ℝ) : ∑ y, exp (θ y) = sumRight R θ + sumWrong R θ :=
  (sum_add_sum_compl R _).symm

private lemma successRate_eq (θ : Y → ℝ) :
    successRate R θ = sumRight R θ / (sumRight R θ + sumWrong R θ) := by
  rw [successRate, ← sum_exp_eq]
  simp only [softmax, ← sum_div]
  rfl

private lemma failureOdds_eq (θ : Y → ℝ) : failureOdds R θ = sumWrong R θ / sumRight R θ := by
  rw [failureOdds, successRate_eq]
  rcases (sumRight_nonneg (R := R) θ).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  have hZ : 0 < sumRight R θ + sumWrong R θ := by linarith [sumWrong_nonneg (R := R) θ]
  field_simp
  ring

omit [DecidableEq Y] in
private lemma failureOdds_nonneg (θ : Y → ℝ) : 0 ≤ failureOdds R θ := by
  classical
  rw [failureOdds_eq]; exact div_nonneg (sumWrong_nonneg θ) (sumRight_nonneg θ)

omit [DecidableEq Y] in
private lemma successRate_eq_inv (hR : R.Nonempty) (θ : Y → ℝ) :
    successRate R θ = 1 / (1 + failureOdds R θ) := by
  classical
  rw [successRate_eq, failureOdds_eq]
  have := sumRight_pos hR θ
  field_simp

omit [DecidableEq Y] in
private lemma successRate_nonneg (θ : Y → ℝ) : 0 ≤ successRate R θ := by
  classical
  rw [successRate_eq]
  exact div_nonneg (sumRight_nonneg θ) (add_nonneg (sumRight_nonneg θ) (sumWrong_nonneg θ))

omit [DecidableEq Y] in
private lemma successRate_le_one (θ : Y → ℝ) : successRate R θ ≤ 1 := by
  classical
  rw [successRate_eq]
  exact div_le_one_of_le₀ (by linarith [sumWrong_nonneg (R := R) θ])
    (add_nonneg (sumRight_nonneg θ) (sumWrong_nonneg θ))

omit [DecidableEq Y] in
-- `1 - J = J U`.
private lemma one_sub_successRate (hR : R.Nonempty) (θ : Y → ℝ) :
    1 - successRate R θ = successRate R θ * failureOdds R θ := by
  classical
  rw [successRate_eq_inv hR]
  have := failureOdds_nonneg (R := R) θ
  field_simp
  ring

omit [DecidableEq Y] in
private lemma successRate_le {θ θ' : Y → ℝ} (hr : ∀ y ∈ R, θ y ≤ θ' y)
    (hw : ∀ y ∉ R, θ' y ≤ θ y) : successRate R θ ≤ successRate R θ' := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [successRate, Finset.eq_empty_of_isEmpty R]
  rw [successRate_eq, successRate_eq]
  have hZ := sum_exp_pos θ
  have hZ' := sum_exp_pos θ'
  rw [sum_exp_eq (R := R)] at hZ hZ'
  have h1 := sumRight_le hr
  have h2 := sumWrong_le hw
  have a1 := sumRight_nonneg (R := R) θ
  have a2 := sumWrong_nonneg (R := R) θ'
  rw [div_le_div_iff₀ hZ hZ']
  nlinarith

omit [DecidableEq Y] in
private lemma successRate_lt {θ θ' : Y → ℝ} (hr : ∀ y ∈ R, θ y ≤ θ' y)
    (hw : ∀ y ∉ R, θ' y ≤ θ y) {y₁ y₂ : Y} (hy₁ : y₁ ∈ R) (h₁ : θ y₁ < θ' y₁) (hy₂ : y₂ ∉ R) :
    successRate R θ < successRate R θ' := by
  classical
  rw [successRate_eq, successRate_eq]
  have h1 : sumRight R θ < sumRight R θ' :=
    sum_lt_sum (fun y hy => exp_le_exp.2 (hr y hy)) ⟨y₁, hy₁, exp_lt_exp.2 h₁⟩
  have h2 := sumWrong_le hw
  have a1 := sumRight_pos ⟨y₁, hy₁⟩ θ
  have a2 := sumWrong_pos hy₂ θ'
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

omit [DecidableEq Y] in
private lemma failureOdds_le {θ θ' : Y → ℝ} (hR : R.Nonempty) (hr : ∀ y ∈ R, θ y ≤ θ' y)
    (hw : ∀ y ∉ R, θ' y ≤ θ y) : failureOdds R θ' ≤ failureOdds R θ := by
  classical
  rw [failureOdds_eq, failureOdds_eq]
  exact div_le_div₀ (sumWrong_nonneg θ) (sumWrong_le hw) (sumRight_pos hR θ) (sumRight_le hr)

omit [DecidableEq Y] in
-- A batch that raises the logit of the right answer `y₀` by at least `s`.
private lemma failureOdds_good {θ θ' : Y → ℝ} (hr : ∀ y ∈ R, θ y ≤ θ' y)
    (hw : ∀ y ∉ R, θ' y ≤ θ y) {y₀ : Y} (hy₀ : y₀ ∈ R) {s : ℝ} (hs : 0 ≤ s)
    (h₀ : θ y₀ + s ≤ θ' y₀) :
    failureOdds R θ' ≤ failureOdds R θ * (1 - (1 - exp (-s)) * (exp (θ y₀) / sumRight R θ)) := by
  classical
  have hR : R.Nonempty := ⟨y₀, hy₀⟩
  set V := sumRight R θ
  set W := sumWrong R θ
  set e := exp (θ y₀)
  set E := exp s
  have hV : 0 < V := sumRight_pos hR θ
  have he : 0 < e := exp_pos _
  have heV : e ≤ V := single_le_sum (f := fun y => exp (θ y)) (fun _ _ => (exp_pos _).le) hy₀
  have hE : 1 ≤ E := one_le_exp hs
  have hW : 0 ≤ W := sumWrong_nonneg θ
  have hV' : V + (E - 1) * e ≤ sumRight R θ' := by
    have h1 : sumRight R θ' = exp (θ' y₀) + ∑ y ∈ R.erase y₀, exp (θ' y) :=
      (add_sum_erase R _ hy₀).symm
    have h2 : V = e + ∑ y ∈ R.erase y₀, exp (θ y) := (add_sum_erase R _ hy₀).symm
    have h3 : ∑ y ∈ R.erase y₀, exp (θ y) ≤ ∑ y ∈ R.erase y₀, exp (θ' y) :=
      sum_le_sum fun y hy => exp_le_exp.2 (hr y (mem_of_mem_erase hy))
    have h4 : E * e ≤ exp (θ' y₀) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    rw [h1, h2]
    linarith
  have hpos : 0 < V + (E - 1) * e := by nlinarith
  rw [failureOdds_eq, failureOdds_eq, exp_neg]
  calc sumWrong R θ' / sumRight R θ' ≤ W / (V + (E - 1) * e) :=
        div_le_div₀ hW (sumWrong_le hw) hpos hV'
    _ ≤ W / V * (1 - (1 - E⁻¹) * (e / V)) := by
        have hE0 : 0 < E := by linarith
        rw [div_le_iff₀ hpos]
        have key : W / V * (1 - (1 - E⁻¹) * (e / V)) * (V + (E - 1) * e) - W =
            W * ((E - 1) ^ 2 * (e * (V - e))) / (E * V ^ 2) := by
          field_simp
          ring
        have : 0 ≤ W * ((E - 1) ^ 2 * (e * (V - e))) / (E * V ^ 2) :=
          div_nonneg (mul_nonneg hW (mul_nonneg (sq_nonneg _) (mul_nonneg he.le (by linarith))))
            (by positivity)
        linarith

end Sums

/-! ### The centered step -/

section Step

variable [DecidableEq Y] {R : Finset Y}

-- The number of times the answer `y` appears in the batch, as a real number.
private noncomputable def count (b : Fin n → Y) (y : Y) : ℝ := ∑ i, if b i = y then 1 else 0

private lemma count_nonneg (b : Fin n → Y) (y : Y) : 0 ≤ count b y :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma one_le_count {b : Fin n → Y} {i : Fin n} : 1 ≤ count b (b i) := by
  have h := single_le_sum (f := fun j => if b j = b i then (1 : ℝ) else 0)
    (fun j _ => by split_ifs <;> norm_num) (mem_univ i)
  simpa [count] using h

-- The mean reward of the batch.
private noncomputable def meanReward (R : Finset Y) (b : Fin n → Y) : ℝ :=
  sampleMean fun j => reward R (b j)

private lemma reward_nonneg (y : Y) : 0 ≤ reward R y := by
  unfold reward; split_ifs <;> norm_num

private lemma reward_le_one (y : Y) : reward R y ≤ 1 := by
  unfold reward; split_ifs <;> norm_num

private lemma meanReward_eq (b : Fin n → Y) :
    meanReward R b = (∑ j, reward R (b j)) / n := by
  rw [meanReward, sampleMean_eq_sum_div, Fintype.card_fin]

private lemma meanReward_nonneg (b : Fin n → Y) : 0 ≤ meanReward R b := by
  rw [meanReward_eq]
  exact div_nonneg (sum_nonneg fun j _ => reward_nonneg _) (Nat.cast_nonneg _)

private lemma meanReward_le_one (b : Fin n → Y) : meanReward R b ≤ 1 := by
  rw [meanReward_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [div_le_one (by exact_mod_cast hn)]
  calc ∑ j, reward R (b j) ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ => reward_le_one _
    _ = n := by simp

private lemma one_sub_meanReward_eq (hn : n ≠ 0) (b : Fin n → Y) :
    1 - meanReward R b = (∑ i, (1 - reward R (b i))) / n := by
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [meanReward_eq, sum_sub_distrib]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

-- With a wrong answer in the batch, `1 - r̄ ≥ 1 / n`.
private lemma one_sub_meanReward_ge {b : Fin n → Y} {j : Fin n} (hj : b j ∉ R) :
    1 / (n : ℝ) ≤ 1 - meanReward R b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos j)
  rw [one_sub_meanReward_eq (Fin.pos j).ne']
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h := single_le_sum (f := fun i => 1 - reward R (b i))
    (fun i _ => by linarith [reward_le_one (R := R) (b i)]) (mem_univ j)
  simpa [reward, hj] using h

-- With a right answer in the batch, `r̄ ≥ 1 / n`.
private lemma meanReward_ge {b : Fin n → Y} {j : Fin n} (hj : b j ∈ R) :
    1 / (n : ℝ) ≤ meanReward R b := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos j)
  rw [meanReward_eq]
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h := single_le_sum (f := fun i => reward R (b i)) (fun i _ => reward_nonneg _) (mem_univ j)
  simpa [reward, hj] using h

private lemma sum_centered (b : Fin n → Y) : ∑ i, centered R b i = 0 := by
  simp only [centered, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sampleMean_eq_sum_div, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

-- A batch of one kind gives no update.
private lemma step_one_kind {b : Fin n → Y} (h : (∀ i, b i ∈ R) ∨ ∀ i, b i ∉ R) (i : Fin n) :
    centered R b i = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  rcases h with h | h
  · have hr : ∀ j, reward R (b j) = 1 := fun j => by simp [reward, h j]
    simp only [centered, hr, sampleMean_eq_sum_div, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp
    ring
  · have hr : ∀ j, reward R (b j) = 0 := fun j => by simp [reward, h j]
    simp [centered, hr, sampleMean_eq_sum_div]

-- For rewards `0` and `1`, the variance of the batch is `r̄ (1 - r̄)`.
private lemma sampleVar_reward (hn : n ≠ 0) (b : Fin n → Y) :
    sampleVar (fun j => reward R (b j)) = meanReward R b * (1 - meanReward R b) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hsq : ∀ j, (reward R (b j) - meanReward R b) ^ 2 =
      reward R (b j) * (1 - 2 * meanReward R b) + meanReward R b ^ 2 := fun j => by
    unfold reward; split_ifs <;> ring
  have hS : ∑ j, reward R (b j) = n * meanReward R b := by
    rw [meanReward_eq]; field_simp
  unfold sampleVar
  change (∑ j, (reward R (b j) - meanReward R b) ^ 2) / Fintype.card (Fin n) = _
  simp_rw [hsq]
  rw [sum_add_distrib, ← sum_mul, hS, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

variable [Fintype Y]

-- The policy-gradient step with centered rewards moves the logit of `y` by
-- `η m / n · count(y) · (reward y - r̄)`.
private lemma pgStep_centered (η m : ℝ) (θ : Y → ℝ) (b : Fin n → Y) (y : Y) :
    pgStep η θ b (fun i => m * centered R b i) y =
      θ y + η / n * (m * count b y * (reward R y - meanReward R b)) := by
  have hsum : ∑ i, m * centered R b i = 0 := by rw [← mul_sum, sum_centered, mul_zero]
  have e1 : ∑ i, m * centered R b i * ((if b i = y then 1 else 0) - softmax θ y) =
      ∑ i, m * centered R b i * (if b i = y then 1 else 0) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, zero_mul, sub_zero]
  have e2 : ∑ i, m * centered R b i * (if b i = y then 1 else 0) =
      m * count b y * (reward R y - meanReward R b) := by
    rw [count, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · unfold centered
      rw [h]
      simp only [meanReward]
      ring
    · simp
  rw [pgStep, e1, e2]

-- The centered step raises the logits of the right answers and lowers those of the wrong ones.
private lemma step_right {η m : ℝ} (hη : 0 ≤ η) (hm : 0 ≤ m) (θ : Y → ℝ) (b : Fin n → Y) :
    ∀ y ∈ R, θ y ≤ pgStep η θ b (fun i => m * centered R b i) y := by
  intro y hy
  rw [pgStep_centered]
  have : reward R y = 1 := by simp [reward, hy]
  rw [this]
  have := meanReward_le_one (R := R) b
  have := count_nonneg b y
  have : 0 ≤ η / n := div_nonneg hη (Nat.cast_nonneg _)
  have : 0 ≤ η / n * (m * count b y * (1 - meanReward R b)) := by positivity
  linarith

private lemma step_wrong {η m : ℝ} (hη : 0 ≤ η) (hm : 0 ≤ m) (θ : Y → ℝ) (b : Fin n → Y) :
    ∀ y ∉ R, pgStep η θ b (fun i => m * centered R b i) y ≤ θ y := by
  intro y hy
  rw [pgStep_centered]
  have : reward R y = 0 := by simp [reward, hy]
  rw [this]
  have := meanReward_nonneg (R := R) b
  have := count_nonneg b y
  have : 0 ≤ η / n := div_nonneg hη (Nat.cast_nonneg _)
  have : 0 ≤ η / n * (m * count b y * meanReward R b) := by positivity
  nlinarith

-- In a batch with the right answer `b i` and a wrong answer, the logit of `b i` rises by at
-- least `η / n²` when `m ≥ 1`.
private lemma step_good {η m : ℝ} (hη : 0 ≤ η) (hm : 1 ≤ m) (θ : Y → ℝ) {b : Fin n → Y}
    {i j : Fin n} (hi : b i ∈ R) (hj : b j ∉ R) :
    θ (b i) + η / n ^ 2 ≤ pgStep η θ b (fun i => m * centered R b i) (b i) := by
  rw [pgStep_centered]
  have : reward R (b i) = 1 := by simp [reward, hi]
  rw [this]
  have h1 := one_sub_meanReward_ge (R := R) hj
  have h2 : 1 ≤ count b (b i) := one_le_count
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos j)
  have h3 : 1 ≤ m * count b (b i) := one_le_mul_of_one_le_of_one_le hm h2
  have h4 : 1 / (n : ℝ) ≤ m * count b (b i) * (1 - meanReward R b) := by
    calc 1 / (n : ℝ) = 1 * (1 / n) := (one_mul _).symm
      _ ≤ m * count b (b i) * (1 - meanReward R b) :=
          mul_le_mul h3 h1 (by positivity) (by linarith)
  have h5 : η / n * (1 / n) ≤ η / n * (m * count b (b i) * (1 - meanReward R b)) :=
    mul_le_mul_of_nonneg_left h4 (div_nonneg hη hn.le)
  have e : η / n * (1 / n) = η / n ^ 2 := by field_simp
  linarith

end Step

/-! ### Batches of independent answers and expectations -/

section Expect

variable [Fintype Y]

-- The weights of the batches of independent answers sum to `1`, for laws `p i` that may differ
-- from one answer to the other (`sum_pi_prod_eq_one` is the case of one law).
private lemma sum_prod_laws_eq_one (p : Fin n → Y → ℝ) (hp : ∀ i, ∑ y, p i y = 1) :
    ∑ b : Fin n → Y, ∏ i, p i (b i) = 1 := by
  rw [← Fintype.prod_sum (fun i (y : Y) => p i y)]
  simp [hp]

-- The joint law of two answers of a batch of independent answers, for laws `p i` that may differ
-- (`expectation_pi_eval_mul_eval` is the case of one law).
private lemma sum_prod_laws_mul_mul (p : Fin n → Y → ℝ) (hp : ∀ i, ∑ y, p i y = 1) {i j : Fin n}
    (hij : i ≠ j) (f g : Y → ℝ) : ∑ b : Fin n → Y, (∏ l, p l (b l)) * (f (b i) * g (b j)) =
      (∑ y, p i y * f y) * ∑ y, p j y * g y := by
  have e : ∀ b : Fin n → Y, (∏ l, p l (b l)) * (f (b i) * g (b j)) =
      ∏ l, (p l (b l) * ((if l = i then f (b l) else 1) * if l = j then g (b l) else 1)) :=
    fun b => by rw [prod_mul_distrib, prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']
  simp_rw [e]
  rw [← Fintype.prod_sum (fun l (y : Y) =>
    p l y * ((if l = i then f y else 1) * if l = j then g y else 1)),
    ← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase (univ.erase i) _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    prod_eq_one fun l hl => ?_]
  · simp [hij, hij.symm]
  · obtain ⟨hlj, hl'⟩ := mem_erase.1 hl
    obtain ⟨hli, -⟩ := mem_erase.1 hl'
    simp [hli, hlj, hp]

variable {w : (Y → ℝ) → (Fin n → Y) → ℝ} {step : (Y → ℝ) → (Fin n → Y) → Y → ℝ}

private lemma expectAfter_mono (hw : ∀ θ b, 0 ≤ w θ b) {f g : (Y → ℝ) → ℝ}
    (hfg : ∀ θ, f θ ≤ g θ) : ∀ T θ, expectAfter w step f T θ ≤ expectAfter w step g T θ := by
  intro T
  induction T with
  | zero => exact hfg
  | succ T ih =>
    intro θ
    exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _) (hw θ b)

private lemma expectAfter_nonneg (hw : ∀ θ b, 0 ≤ w θ b) {f : (Y → ℝ) → ℝ}
    (hf : ∀ θ, 0 ≤ f θ) : ∀ T θ, 0 ≤ expectAfter w step f T θ := by
  intro T
  induction T with
  | zero => exact hf
  | succ T ih =>
    intro θ
    exact sum_nonneg fun b _ => mul_nonneg (hw θ b) (ih _)

private lemma policyWeight_nonneg (θ : Y → ℝ) (b : Fin n → Y) : 0 ≤ policyWeight θ b := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [policyWeight]
    · exact isEmptyElim (b ⟨0, hn⟩)
  exact prod_nonneg fun i _ => (softmax_pos θ _).le

end Expect

/-! ### The tangents of `u / (1 + k u)` and of `1 / (x + a)` -/

-- `u ↦ u / (1 + k u)` lies below its tangents on `[0, ∞)`.
private lemma div_one_add_le {k x m : ℝ} (hk : 0 ≤ k) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    x / (1 + k * x) ≤ m / (1 + k * m) + (x - m) / (1 + k * m) ^ 2 := by
  have h1 : 0 < 1 + k * x := by positivity
  have h2 : 0 < 1 + k * m := by positivity
  have key : m / (1 + k * m) + (x - m) / (1 + k * m) ^ 2 - x / (1 + k * x) =
      k * (x - m) ^ 2 / ((1 + k * x) * (1 + k * m) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ k * (x - m) ^ 2 / ((1 + k * x) * (1 + k * m) ^ 2) := by positivity
  linarith

-- `x ↦ 1 / (x + a)` lies above its tangents on `(0, ∞)`.
private lemma one_div_add_ge {a x m : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hm : 0 < m) :
    1 / (m + a) - (x - m) / (m + a) ^ 2 ≤ 1 / (x + a) := by
  have h1 : 0 < x + a := by linarith
  have h2 : 0 < m + a := by linarith
  have key : 1 / (x + a) - (1 / (m + a) - (x - m) / (m + a) ^ 2) =
      (x - m) ^ 2 / ((x + a) * (m + a) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ (x - m) ^ 2 / ((x + a) * (m + a) ^ 2) := by positivity
  linarith

/-! ### One step of the policy's own answers -/

section OwnStep

variable [Fintype Y] [DecidableEq Y] {R : Finset Y}

omit [DecidableEq Y] in
private lemma exp_div_sumRight (hY : Nonempty Y) (θ : Y → ℝ) (y : Y) :
    exp (θ y) / sumRight R θ = softmax θ y / successRate R θ := by
  classical
  have hZ : 0 < sumRight R θ + sumWrong R θ := by rw [← sum_exp_eq]; exact sum_exp_pos θ
  rw [successRate_eq, softmax, sum_exp_eq (R := R)]
  rcases (sumRight_nonneg (R := R) θ).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  field_simp

private lemma sum_softmax_reward (hY : Nonempty Y) (θ : Y → ℝ) :
    ∑ y, softmax θ y * (1 - reward R y) = 1 - successRate R θ := by
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_softmax, reward, mul_ite, mul_zero,
    sum_ite_mem, univ_inter]
  rfl

-- Expected failure odds after one step with a batch of the policy's own answers.
private lemma own_step (hn : 2 ≤ n) (hR : R.Nonempty) {m : (Fin n → Y) → ℝ}
    (hm0 : ∀ b, 0 ≤ m b) (hm1 : ∀ b, (∃ i, b i ∈ R) → (∃ i, b i ∉ R) → 1 ≤ m b)
    {η : ℝ} (hη : 0 ≤ η) (θ : Y → ℝ) :
    ∑ b, policyWeight θ b * failureOdds R (centeredStep R η m θ b) ≤
      failureOdds R θ - (1 - exp (-(η / n ^ 2))) * (1 - successRate R θ) ^ 2 / R.card := by
  obtain ⟨y₀, hy₀⟩ := hR
  have hY : Nonempty Y := ⟨y₀⟩
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set U := failureOdds R θ with hU
  set J := successRate R θ with hJ
  set κ := 1 - exp (-(η / n ^ 2)) with hκ
  have hκ0 : 0 ≤ κ := by
    have : 0 ≤ η / n ^ 2 := by positivity
    rw [hκ, sub_nonneg]; exact exp_le_one_iff.2 (by linarith)
  have hJ0 : 0 < J := by
    rw [hJ, successRate_eq]
    have := sumRight_pos (R := R) ⟨y₀, hy₀⟩ θ
    exact div_pos this (by linarith [sumWrong_nonneg (R := R) θ])
  have hU0 : 0 ≤ U := failureOdds_nonneg θ
  set F : Y → ℝ := fun y => reward R y * (softmax θ y / J) with hF
  set G : Y → ℝ := fun y => 1 - reward R y with hG
  -- the failure odds after one step, batch by batch
  have hpt : ∀ b, failureOdds R (centeredStep R η m θ b) ≤ U - U * κ * (F (b i0) * G (b i1)) := by
    intro b
    by_cases h : b i0 ∈ R ∧ b i1 ∉ R
    · have hg := failureOdds_good (step_right hη (hm0 b) θ b) (step_wrong hη (hm0 b) θ b) h.1
        (div_nonneg hη (by positivity)) (step_good hη (hm1 b ⟨i0, h.1⟩ ⟨i1, h.2⟩) θ h.1 h.2)
      rw [exp_div_sumRight hY] at hg
      have : F (b i0) * G (b i1) = softmax θ (b i0) / J := by simp [hF, hG, reward, h.1, h.2]
      rw [this]
      unfold centeredStep
      linarith
    · have : F (b i0) * G (b i1) = 0 := by
        by_cases h0 : b i0 ∈ R
        · have h1 : b i1 ∈ R := by by_contra h1; exact h ⟨h0, h1⟩
          simp [hG, reward, h1]
        · simp [hF, reward, h0]
      rw [this, mul_zero, sub_zero]
      exact failureOdds_le ⟨y₀, hy₀⟩ (step_right hη (hm0 b) θ b) (step_wrong hη (hm0 b) θ b)
  have hw1 : ∑ b : Fin n → Y, policyWeight θ b = 1 := sum_pi_prod_eq_one (sum_softmax θ)
  have hsum : ∑ b, policyWeight θ b * (U - U * κ * (F (b i0) * G (b i1))) =
      U - U * κ * ((∑ y, softmax θ y * F y) * ∑ y, softmax θ y * G y) := by
    rw [show (∑ y, softmax θ y * F y) * ∑ y, softmax θ y * G y =
      ∑ b : Fin n → Y, (∏ l, softmax θ (b l)) * (F (b i0) * G (b i1)) from
      (expectation_pi_eval_mul_eval (sum_softmax θ) hi F G).symm]
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, hw1, one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    simp only [policyWeight]
    ring
  have hGsum : ∑ y, softmax θ y * G y = 1 - J := sum_softmax_reward hY θ
  set S := ∑ y ∈ R, softmax θ y ^ 2 with hS
  have hFsum : ∑ y, softmax θ y * F y = S / J := by
    simp only [hF, reward, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, hS, sum_div]
    exact sum_congr rfl fun y _ => by ring
  have hCS : J ^ 2 ≤ R.card * S := sq_sum_le_card_mul_sum_sq
  have hcard : (0 : ℝ) < R.card := by exact_mod_cast card_pos.2 ⟨y₀, hy₀⟩
  have hUJ : 1 - J = J * U := one_sub_successRate ⟨y₀, hy₀⟩ θ
  have hJ1 : J ≤ 1 := successRate_le_one θ
  calc ∑ b, policyWeight θ b * failureOdds R (centeredStep R η m θ b)
      ≤ ∑ b, policyWeight θ b * (U - U * κ * (F (b i0) * G (b i1))) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) (policyWeight_nonneg θ b)
    _ = U - U * κ * (S / J * (1 - J)) := by rw [hsum, hFsum, hGsum]
    _ ≤ U - κ * (1 - J) ^ 2 / R.card := by
        have h1 : J * U / R.card ≤ U * (S / J) := by
          rw [div_le_iff₀ hcard]
          have : J ^ 2 / J ≤ R.card * S / J := div_le_div_of_nonneg_right hCS hJ0.le
          rw [sq, mul_div_assoc, div_self hJ0.ne', mul_one, mul_div_assoc] at this
          nlinarith
        have h2 : κ * (1 - J) ^ 2 / R.card = κ * (1 - J) * (J * U / R.card) := by
          rw [← hUJ]; ring
        rw [h2]
        have h3 : 0 ≤ κ * (1 - J) := mul_nonneg hκ0 (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left h1 h3]

-- The centered step with `m · r̄ (1 - r̄) ≤ 1 / 2` moves no logit by more than `η / 2`.
private lemma step_right_le {η m : ℝ} (hη : 0 ≤ η) (θ : Y → ℝ) (b : Fin n → Y)
    (hm : m * (meanReward R b * (1 - meanReward R b)) ≤ 1 / 2) :
    ∀ y ∈ R, pgStep η θ b (fun i => m * centered R b i) y ≤ θ y + η / 2 := by
  intro y hy
  rw [pgStep_centered]
  have : reward R y = 1 := by simp [reward, hy]
  rw [this]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : count b y ≤ n * meanReward R b := by
    rw [meanReward_eq, mul_div_cancel₀ _ hn'.ne']
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · simp [reward, h, hy]
    · exact reward_nonneg _
  have h1 := meanReward_le_one (R := R) b
  have key : m * count b y * (1 - meanReward R b) ≤ n / 2 := by
    rcases le_or_gt 0 m with hm0 | hm0
    · calc m * count b y * (1 - meanReward R b) ≤ m * (n * meanReward R b) * (1 - meanReward R b) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hm0) (by linarith)
        _ = n * (m * (meanReward R b * (1 - meanReward R b))) := by ring
        _ ≤ n * (1 / 2) := mul_le_mul_of_nonneg_left hm hn'.le
        _ = n / 2 := by ring
    · have : 0 ≤ count b y * (1 - meanReward R b) :=
        mul_nonneg (count_nonneg b y) (by linarith)
      nlinarith
  have : η / n * (m * count b y * (1 - meanReward R b)) ≤ η / n * (n / 2) :=
    mul_le_mul_of_nonneg_left key (div_nonneg hη hn'.le)
  have e : η / n * (n / 2) = η / 2 := by field_simp
  linarith

private lemma step_wrong_ge {η m : ℝ} (hη : 0 ≤ η) (θ : Y → ℝ) (b : Fin n → Y)
    (hm : m * (meanReward R b * (1 - meanReward R b)) ≤ 1 / 2) :
    ∀ y ∉ R, θ y - η / 2 ≤ pgStep η θ b (fun i => m * centered R b i) y := by
  intro y hy
  rw [pgStep_centered]
  have : reward R y = 0 := by simp [reward, hy]
  rw [this]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : count b y ≤ n * (1 - meanReward R b) := by
    rw [one_sub_meanReward_eq hn.ne', mul_div_cancel₀ _ hn'.ne']
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · simp [reward, h, hy]
    · linarith [reward_le_one (R := R) (b i)]
  have h1 := meanReward_nonneg (R := R) b
  have key : m * count b y * meanReward R b ≤ n / 2 := by
    rcases le_or_gt 0 m with hm0 | hm0
    · calc m * count b y * meanReward R b ≤ m * (n * (1 - meanReward R b)) * meanReward R b :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hm0) h1
        _ = n * (m * (meanReward R b * (1 - meanReward R b))) := by ring
        _ ≤ n * (1 / 2) := mul_le_mul_of_nonneg_left hm hn'.le
        _ = n / 2 := by ring
    · have : 0 ≤ count b y * meanReward R b := mul_nonneg (count_nonneg b y) h1
      nlinarith
  have : η / n * (m * count b y * meanReward R b) ≤ η / n * (n / 2) :=
    mul_le_mul_of_nonneg_left key (div_nonneg hη hn'.le)
  have e : η / n * (n / 2) = η / 2 := by field_simp
  have e2 : η / n * (m * count b y * (0 - meanReward R b)) =
      -(η / n * (m * count b y * meanReward R b)) := by ring
  rw [e2]
  linarith

-- Expected inverse failure odds after one step with a batch of the policy's own answers.
private lemma own_step_lower (hR : R.Nonempty) {y₁ : Y} (hy₁ : y₁ ∉ R) {m : (Fin n → Y) → ℝ}
    (hm : ∀ b, m b * (meanReward R b * (1 - meanReward R b)) ≤ 1 / 2) {η : ℝ} (hη : 0 ≤ η)
    (θ : Y → ℝ) :
    ∑ b, policyWeight θ b * (1 / failureOdds R (centeredStep R η m θ b)) ≤
      1 / failureOdds R θ + n * (exp η - 1) * successRate R θ := by
  have hY : Nonempty Y := ⟨y₁⟩
  have hUpos : ∀ θ', 0 < failureOdds R θ' := fun θ' => by
    rw [failureOdds_eq]; exact div_pos (sumWrong_pos hy₁ θ') (sumRight_pos hR θ')
  have hE : 0 ≤ exp η - 1 := by linarith [one_le_exp hη]
  set G : Y → ℝ := fun y => 1 - reward R y with hG
  have hpt : ∀ b, 1 / failureOdds R (centeredStep R η m θ b) ≤
      1 / failureOdds R θ * (1 + (exp η - 1) * ∑ i, G (b i)) := by
    intro b
    by_cases h : ∃ i, b i ∉ R
    · obtain ⟨i, hi⟩ := h
      have hG1 : 1 ≤ ∑ i, G (b i) := by
        have := single_le_sum (f := fun j => G (b j))
          (fun j _ => by simp only [hG]; linarith [reward_le_one (R := R) (b j)]) (mem_univ i)
        simpa [hG, reward, hi] using this
      have hV : sumRight R (centeredStep R η m θ b) ≤ exp (η / 2) * sumRight R θ := by
        rw [sumRight, sumRight, mul_sum]
        exact sum_le_sum fun y hy => by
          rw [← exp_add]
          have := step_right_le hη θ b (hm b) y hy
          unfold centeredStep
          exact exp_le_exp.2 (by linarith)
      have hW : exp (-(η / 2)) * sumWrong R θ ≤ sumWrong R (centeredStep R η m θ b) := by
        rw [sumWrong, sumWrong, mul_sum]
        exact sum_le_sum fun y hy => by
          rw [← exp_add]
          have := step_wrong_ge hη θ b (hm b) y (mem_compl.1 hy)
          unfold centeredStep
          exact exp_le_exp.2 (by linarith)
      have hW0 := sumWrong_pos hy₁ θ
      have hV0 := sumRight_pos hR θ
      have h1 : 1 / failureOdds R (centeredStep R η m θ b) ≤ exp η * (1 / failureOdds R θ) := by
        rw [failureOdds_eq, failureOdds_eq, one_div_div, one_div_div]
        have hW' := sumWrong_pos hy₁ (centeredStep R η m θ b)
        rw [div_le_iff₀ hW']
        have e : exp η = exp (η / 2) / exp (-(η / 2)) := by rw [← exp_sub]; ring_nf
        rw [e]
        have hpos : 0 < exp (-(η / 2)) := exp_pos _
        calc sumRight R (centeredStep R η m θ b) ≤ exp (η / 2) * sumRight R θ := hV
          _ = exp (η / 2) / exp (-(η / 2)) * (sumRight R θ / sumWrong R θ) *
                (exp (-(η / 2)) * sumWrong R θ) := by field_simp
          _ ≤ exp (η / 2) / exp (-(η / 2)) * (sumRight R θ / sumWrong R θ) *
                sumWrong R (centeredStep R η m θ b) :=
              mul_le_mul_of_nonneg_left hW (by positivity)
      have hU0 : 0 < 1 / failureOdds R θ := one_div_pos.2 (hUpos θ)
      calc 1 / failureOdds R (centeredStep R η m θ b) ≤ exp η * (1 / failureOdds R θ) := h1
        _ = 1 / failureOdds R θ * (1 + (exp η - 1) * 1) := by ring
        _ ≤ 1 / failureOdds R θ * (1 + (exp η - 1) * ∑ i, G (b i)) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hU0.le
    · push Not at h
      have hc : ∀ i, centered R b i = 0 := step_one_kind (Or.inl h)
      have hθ : centeredStep R η m θ b = θ := by
        funext y; simp [centeredStep, pgStep, hc]
      have hG0 : ∑ i, G (b i) = 0 := sum_eq_zero fun i _ => by simp [hG, reward, h i]
      rw [hθ, hG0]
      simp
  have hw1 : ∑ b : Fin n → Y, policyWeight θ b = 1 := sum_pi_prod_eq_one (sum_softmax θ)
  have hmarg : ∀ i : Fin n, ∑ b : Fin n → Y, policyWeight θ b * G (b i) =
      1 - successRate R θ := fun i => by
    rw [← sum_softmax_reward hY θ]
    exact expectation_pi_eval (sum_softmax θ) i G
  have hUJ : 1 - successRate R θ = successRate R θ * failureOdds R θ :=
    one_sub_successRate hR θ
  have hexp : ∀ b : Fin n → Y, policyWeight θ b *
      (1 / failureOdds R θ * (1 + (exp η - 1) * ∑ i, G (b i))) =
      1 / failureOdds R θ * policyWeight θ b +
        1 / failureOdds R θ * (exp η - 1) * ∑ i, policyWeight θ b * G (b i) := fun b => by
    rw [← mul_sum]; ring
  calc ∑ b, policyWeight θ b * (1 / failureOdds R (centeredStep R η m θ b))
      ≤ ∑ b, policyWeight θ b * (1 / failureOdds R θ * (1 + (exp η - 1) * ∑ i, G (b i))) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) (policyWeight_nonneg θ b)
    _ = 1 / failureOdds R θ * (1 + (exp η - 1) * ∑ i, ∑ b, policyWeight θ b * G (b i)) := by
        rw [sum_comm (f := fun i b => policyWeight θ b * G (b i)),
          sum_congr rfl fun b _ => hexp b, sum_add_distrib, ← mul_sum, hw1, ← mul_sum]
        ring
    _ = 1 / failureOdds R θ + n * (exp η - 1) * successRate R θ := by
        simp only [hmarg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hUJ]
        have := hUpos θ
        field_simp

end OwnStep


/-! ### The theorems -/

variable [Fintype Y] [DecidableEq Y] {R : Finset Y}

/-- **With the batch mean as baseline, a step of policy gradient of a tabular softmax policy never
lowers the success rate, for every batch, every step size $\eta \ge 0$ and every factor $m \ge 0$.**
One problem has a finite set $Y$ of answers, of which those in $R$ are right: a checker without
errors gives the reward $r(y) = 1$ for $y \in R$ and $r(y) = 0$ otherwise. A tabular softmax policy
has one logit $\theta(y)$ per answer and samples $y$ with probability $\pi_\theta(y) = e^{\theta(y)}
/ \sum_{y'} e^{\theta(y')}$; its success rate is $J(\theta) = \sum_{y \in R} \pi_\theta(y)$ and its
failure odds are $U(\theta) = (1 - J(\theta)) / J(\theta)$, with $U = 0$ if $J = 0$. A batch $b_1,
\dots, b_n$ of answers, with mean reward $\bar r = \frac{1}{n} \sum_i r(b_i)$, gives the step of
policy gradient with the batch mean as baseline

$$\theta'(y) = \theta(y) + \frac{\eta}{n} \sum_{i=1}^{n} m\, (r(b_i) - \bar r)\,
  \bigl(1[b_i = y] - \pi_\theta(y)\bigr),$$

with step size $\eta$ and a factor $m$; $m = 1$ is the plain mean baseline, and $m = 1 / \sqrt{s^2 +
\varepsilon}$, with $s^2 = \frac{1}{n} \sum_i (r(b_i) - \bar r)^2$, is the normalization of
group-relative policy optimization. Division by zero and the square root of a negative real are read
as zero. Then, for all logits $\theta$, every batch and all real $\eta, m, \varepsilon$:

1. for all advantages $A_1, \dots, A_n$ with $\sum_i A_i = 0$, the step
   $\theta(y) + \frac{\eta}{n} \sum_i A_i (1[b_i = y] - \pi_\theta(y))$ equals
   $\theta(y) + \frac{\eta}{n} \sum_i A_i 1[b_i = y]$;
2. if $\eta \ge 0$ and $m \ge 0$, then $J(\theta') \ge J(\theta)$, whatever the source of the batch;
3. if the batch has only right answers or only wrong ones, then $\theta' = \theta$;
4. if $\eta > 0$, $m > 0$ and the batch has a right answer and a wrong one, then
   $J(\theta') > J(\theta)$;
5. the group-relative advantages $(r(b_i) - \bar r) / \sqrt{s^2 + \varepsilon}$ are the centered
   rewards times $m = 1 / \sqrt{s^2 + \varepsilon}$;
6. if $0 \le \varepsilon \le 3/4$ and the batch has a right answer and a wrong one, then
   $1 / \sqrt{s^2 + \varepsilon} \ge 1$;
7. if $\varepsilon \ge 0$, then $\bar r (1 - \bar r) / \sqrt{s^2 + \varepsilon} \le 1/2$.

Source: derived here. Group-relative policy optimization, whose advantages are the rewards of a
group of answers centered by their mean and divided by their standard deviation, is from Z. Shao, P.
Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath:
Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint, 2024 (not read;
unverified). -/
theorem centered_step (θ : Y → ℝ) (b : Fin n → Y) (η m ε : ℝ) :
    (∀ A : Fin n → ℝ, ∑ i, A i = 0 → ∀ y,
      pgStep η θ b A y = θ y + η / n * ∑ i, A i * (if b i = y then 1 else 0)) ∧
    (0 ≤ η → 0 ≤ m →
      successRate R θ ≤ successRate R (pgStep η θ b fun i => m * centered R b i)) ∧
    ((∀ i, b i ∈ R) ∨ (∀ i, b i ∉ R) → (pgStep η θ b fun i => m * centered R b i) = θ) ∧
    (0 < η → 0 < m → (∃ i, b i ∈ R) → (∃ i, b i ∉ R) →
      successRate R θ < successRate R (pgStep η θ b fun i => m * centered R b i)) ∧
    groupAdvantage (fun i => reward R (b i)) ε =
      (fun i => (√(sampleVar (fun j => reward R (b j)) + ε))⁻¹ * centered R b i) ∧
    (0 ≤ ε → ε ≤ 3 / 4 → (∃ i, b i ∈ R) → (∃ i, b i ∉ R) →
      1 ≤ (√(sampleVar (fun j => reward R (b j)) + ε))⁻¹) ∧
    (0 ≤ ε → (√(sampleVar (fun j => reward R (b j)) + ε))⁻¹ *
      ((sampleMean fun j => reward R (b j)) * (1 - sampleMean fun j => reward R (b j))) ≤
        1 / 2) := by
  refine ⟨fun A hA y => ?_, fun hη hm => successRate_le (step_right hη hm θ b)
    (step_wrong hη hm θ b), fun h => ?_, fun hη hm ⟨i, hi⟩ ⟨j, hj⟩ => ?_, ?_,
    fun hε0 hε1 ⟨i, hi⟩ ⟨j, hj⟩ => ?_, fun hε0 => ?_⟩
  · rw [pgStep]
    congr 2
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hA, zero_mul, sub_zero]
  · funext y
    simp [pgStep, step_one_kind h]
  · refine successRate_lt (step_right hη.le hm.le θ b) (step_wrong hη.le hm.le θ b) hi ?_ hj
    rw [pgStep_centered]
    have : reward R (b i) = 1 := by simp [reward, hi]
    rw [this]
    have h1 := one_sub_meanReward_ge (R := R) hj
    have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos j)
    have h2 : 1 ≤ count b (b i) := one_le_count
    have : 0 < η / n * (m * count b (b i) * (1 - meanReward R b)) := by
      have : 0 < 1 - meanReward R b := lt_of_lt_of_le (by positivity) h1
      positivity
    linarith
  · funext i
    simp only [groupAdvantage, centered, div_eq_inv_mul]
  · have hn : n ≠ 0 := (Fin.pos i).ne'
    rw [sampleVar_reward hn]
    have h1 := meanReward_ge (R := R) hi
    have h2 := one_sub_meanReward_ge (R := R) hj
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Fin.pos i)
    have hv0 : 0 < meanReward R b * (1 - meanReward R b) :=
      mul_pos (lt_of_lt_of_le (by positivity) h1) (lt_of_lt_of_le (by positivity) h2)
    have hv1 : meanReward R b * (1 - meanReward R b) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (meanReward R b - 1 / 2)]
    have hpos : 0 < √(meanReward R b * (1 - meanReward R b) + ε) :=
      Real.sqrt_pos.2 (by linarith)
    rw [one_le_inv₀ hpos]
    calc √(meanReward R b * (1 - meanReward R b) + ε) ≤ √1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  · change (√(sampleVar (fun j => reward R (b j)) + ε))⁻¹ *
      (meanReward R b * (1 - meanReward R b)) ≤ 1 / 2
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [meanReward, sampleMean_eq_sum_div]
    rw [sampleVar_reward hn.ne']
    set v := meanReward R b * (1 - meanReward R b) with hv
    have hv0 : 0 ≤ v :=
      mul_nonneg (meanReward_nonneg b) (by linarith [meanReward_le_one (R := R) b])
    have hv1 : v ≤ 1 / 4 := by nlinarith [sq_nonneg (meanReward R b - 1 / 2)]
    have hsv : √v ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = √(1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hv1
    have hvv : v ≤ 1 / 2 * √(v + ε) := by
      calc v = √v * √v := (Real.mul_self_sqrt hv0).symm
        _ ≤ 1 / 2 * √v := mul_le_mul_of_nonneg_right hsv (Real.sqrt_nonneg v)
        _ ≤ 1 / 2 * √(v + ε) := by
            gcongr
            linarith
    rcases (Real.sqrt_nonneg (v + ε)).eq_or_lt with h0 | hpos
    · rw [← h0, inv_zero, zero_mul]; norm_num
    rw [inv_mul_le_iff₀ hpos]
    linarith

/-- **With batches of $n \ge 2$ independent answers of the policy, a nonempty set of right answers
and a factor $m \ge 0$ that is at least $1$ on batches with a right and a wrong answer, the expected
failure rate after $T \ge 1$ steps of size $\eta > 0$ is at most $|R|/(J_0^2 (1 - e^{-\eta/n^2})
T)$.** One problem has a finite set $Y$ of answers, of which those in $R$ are right: a checker
without errors gives the reward $r(y) = 1$ for $y \in R$ and $r(y) = 0$ otherwise. A tabular softmax
policy has one logit $\theta(y)$ per answer and samples $y$ with probability $\pi_\theta(y) =
e^{\theta(y)} / \sum_{y'} e^{\theta(y')}$; its success rate is $J(\theta) = \sum_{y \in R}
\pi_\theta(y)$ and its failure odds are $U(\theta) = (1 - J(\theta)) / J(\theta)$. A batch $b_1,
\dots, b_n$ of answers, with mean reward $\bar r = \frac{1}{n} \sum_i r(b_i)$, gives the step of
policy gradient with the batch mean as baseline

$$\theta'(y) = \theta(y) + \frac{\eta}{n} \sum_{i=1}^{n} m\, (r(b_i) - \bar r)\,
  \bigl(1[b_i = y] - \pi_\theta(y)\bigr),$$

with step size $\eta$ and a factor $m$; $m = 1$ is the plain mean baseline, and
$m = 1 / \sqrt{s^2 + \varepsilon}$, with $s^2 = \frac{1}{n} \sum_i (r(b_i) - \bar r)^2$, is the
normalization of group-relative policy optimization. Here each batch consists of $n \ge 2$
independent answers of the current policy, $R$ is not empty, $\eta \ge 0$, and the factor $m$ may
depend on the batch, with $m \ge 0$ always and $m \ge 1$ when the batch has a right answer and a
wrong one. Each step uses a new batch drawn given the current logits, and $\mathbb{E} U_T$ is the
expected failure odds after $T$ steps from the logits $\theta_0$, with $J_0 = J(\theta_0)$ and
$U_0 = U(\theta_0)$. Let $c = (1 - e^{-\eta / n^2}) J_0^2 / |R|$. Then for every $T$:

1. $\mathbb{E} U_T \le U_0 / (1 + c T U_0)$;
2. the expected failure rate $\mathbb{E}[1 - J_T]$ is at most $U_0 / (1 + c T U_0)$;
3. if $\eta > 0$ and $T \ge 1$, then
   $\mathbb{E}[1 - J_T] \le |R| / (J_0^2 (1 - e^{-\eta / n^2}) T)$.

Source: derived here. Group-relative policy optimization, whose advantages are the rewards of a
group of answers centered by their mean and divided by their standard deviation, is from Z. Shao, P.
Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath:
Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint, 2024 (not read;
unverified). -/
theorem own_answers_upper (hn : 2 ≤ n) (hR : R.Nonempty) (m : (Fin n → Y) → ℝ)
    (hm0 : ∀ b, 0 ≤ m b) (hm1 : ∀ b, (∃ i, b i ∈ R) → (∃ i, b i ∉ R) → 1 ≤ m b)
    {η : ℝ} (hη : 0 ≤ η) (θ₀ : Y → ℝ) (T : ℕ) :
    expectAfter policyWeight (centeredStep R η m) (failureOdds R) T θ₀ ≤
        failureOdds R θ₀ / (1 + (1 - exp (-(η / n ^ 2))) * successRate R θ₀ ^ 2 / R.card * T *
          failureOdds R θ₀) ∧
      expectAfter policyWeight (centeredStep R η m) (fun θ => 1 - successRate R θ) T θ₀ ≤
        failureOdds R θ₀ / (1 + (1 - exp (-(η / n ^ 2))) * successRate R θ₀ ^ 2 / R.card * T *
          failureOdds R θ₀) ∧
      (0 < η → 1 ≤ T →
        expectAfter policyWeight (centeredStep R η m) (fun θ => 1 - successRate R θ) T θ₀ ≤
          R.card / (successRate R θ₀ ^ 2 * (1 - exp (-(η / n ^ 2))) * T)) := by
  obtain ⟨y₀, hy₀⟩ := hR
  have hY : Nonempty Y := ⟨y₀⟩
  set U₀ := failureOdds R θ₀ with hU₀
  set J₀ := successRate R θ₀ with hJ₀
  set κ := 1 - exp (-(η / n ^ 2)) with hκ
  set c := κ * J₀ ^ 2 / R.card with hc
  have hκ0 : 0 ≤ κ := by
    rw [hκ, sub_nonneg]
    have : 0 ≤ η / n ^ 2 := by positivity
    exact exp_le_one_iff.2 (by linarith)
  have hκ1 : κ ≤ 1 := by rw [hκ]; linarith [exp_pos (-(η / n ^ 2))]
  have hcard : (1 : ℝ) ≤ R.card := by exact_mod_cast card_pos.2 ⟨y₀, hy₀⟩
  have hc0 : 0 ≤ c := div_nonneg (mul_nonneg hκ0 (sq_nonneg _)) (by linarith)
  have hJ₀0 : 0 ≤ J₀ := successRate_nonneg θ₀
  have hU₀0 : 0 ≤ U₀ := failureOdds_nonneg θ₀
  have hJinv : ∀ θ, successRate R θ = 1 / (1 + failureOdds R θ) :=
    successRate_eq_inv ⟨y₀, hy₀⟩
  -- `c U ≤ 1` and `c U² ≤ κ (1 - J)² / |R|` while `U ≤ U₀`
  have hcU : ∀ θ, failureOdds R θ ≤ U₀ → c * failureOdds R θ ≤ 1 := fun θ hθ => by
    have h1 : J₀ * U₀ ≤ 1 := by
      rw [← one_sub_successRate ⟨y₀, hy₀⟩ θ₀]; linarith [successRate_nonneg (R := R) θ₀]
    have h2 : c ≤ J₀ ^ 2 := by
      rw [hc, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg J₀]
    have h3 : J₀ ≤ 1 := successRate_le_one θ₀
    have := failureOdds_nonneg (R := R) θ
    nlinarith [mul_le_mul h2 hθ this (sq_nonneg J₀)]
  have hdec : ∀ θ, failureOdds R θ ≤ U₀ →
      c * failureOdds R θ ^ 2 ≤ κ * (1 - successRate R θ) ^ 2 / R.card := fun θ hθ => by
    have hJ : J₀ ≤ successRate R θ := by
      rw [hJinv θ, hJ₀, hJinv θ₀]
      exact one_div_le_one_div_of_le (by linarith [failureOdds_nonneg (R := R) θ])
        (by linarith)
    rw [one_sub_successRate ⟨y₀, hy₀⟩ θ]
    have e : c * failureOdds R θ ^ 2 = κ * (J₀ ^ 2 * failureOdds R θ ^ 2) / R.card := by
      rw [hc]; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have : J₀ ^ 2 * failureOdds R θ ^ 2 ≤ (successRate R θ * failureOdds R θ) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ₀0 hJ 2) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left this hκ0
  -- the induction
  have claim : ∀ T θ, failureOdds R θ ≤ U₀ →
      expectAfter policyWeight (centeredStep R η m) (failureOdds R) T θ ≤
        failureOdds R θ / (1 + c * T * failureOdds R θ) := by
    intro T
    induction T with
    | zero => intro θ _; simp [expectAfter]
    | succ T ih =>
      intro θ hθ
      have hstepU : ∀ b, failureOdds R (centeredStep R η m θ b) ≤ failureOdds R θ := fun b =>
        failureOdds_le ⟨y₀, hy₀⟩ (step_right hη (hm0 b) θ b) (step_wrong hη (hm0 b) θ b)
      have hw1 : ∑ b : Fin n → Y, policyWeight θ b = 1 := sum_pi_prod_eq_one (sum_softmax θ)
      set M := ∑ b, policyWeight θ b * failureOdds R (centeredStep R η m θ b) with hM
      set u := failureOdds R θ with hu
      have hu0 : 0 ≤ u := failureOdds_nonneg θ
      have hM0 : 0 ≤ M := sum_nonneg fun b _ =>
        mul_nonneg (policyWeight_nonneg θ b) (failureOdds_nonneg _)
      have hMle : M ≤ u - c * u ^ 2 :=
        (own_step hn ⟨y₀, hy₀⟩ hm0 hm1 hη θ).trans (by linarith [hdec θ hθ])
      have hk : 0 ≤ c * T := mul_nonneg hc0 (Nat.cast_nonneg T)
      have hcu : c * u ≤ 1 := hcU θ hθ
      calc expectAfter policyWeight (centeredStep R η m) (failureOdds R) (T + 1) θ
          = ∑ b, policyWeight θ b *
              expectAfter policyWeight (centeredStep R η m) (failureOdds R) T
                (centeredStep R η m θ b) := rfl
        _ ≤ ∑ b, policyWeight θ b * (failureOdds R (centeredStep R η m θ b) /
              (1 + c * T * failureOdds R (centeredStep R η m θ b))) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
              (ih _ ((hstepU b).trans hθ)) (policyWeight_nonneg θ b)
        _ ≤ ∑ b, policyWeight θ b * (M / (1 + c * T * M) +
              (failureOdds R (centeredStep R η m θ b) - M) / (1 + c * T * M) ^ 2) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
              (div_one_add_le hk (failureOdds_nonneg _) hM0) (policyWeight_nonneg θ b)
        _ = M / (1 + c * T * M) := by
            have e : ∀ b : Fin n → Y, policyWeight θ b * (M / (1 + c * T * M) +
                (failureOdds R (centeredStep R η m θ b) - M) / (1 + c * T * M) ^ 2) =
                M / (1 + c * T * M) * policyWeight θ b +
                  (policyWeight θ b * failureOdds R (centeredStep R η m θ b) -
                    M * policyWeight θ b) / (1 + c * T * M) ^ 2 := fun b => by ring
            rw [sum_congr rfl fun b _ => e b, sum_add_distrib, ← mul_sum, hw1, ← sum_div,
              sum_sub_distrib, ← mul_sum, hw1, ← hM]
            ring
        _ ≤ (u - c * u ^ 2) / (1 + c * T * (u - c * u ^ 2)) := by
            rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
            nlinarith
        _ ≤ u / (1 + c * ((T + 1 : ℕ) : ℝ) * u) := by
            have h1 : 0 ≤ u - c * u ^ 2 := by nlinarith
            rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
            push_cast
            nlinarith [mul_nonneg (sq_nonneg c) (pow_nonneg hu0 3)]
  have h1 := claim T θ₀ le_rfl
  have hmono := expectAfter_mono (step := centeredStep R η m) policyWeight_nonneg
    (f := fun θ => 1 - successRate R θ) (g := failureOdds R) (fun θ => by
      rw [one_sub_successRate ⟨y₀, hy₀⟩ θ]
      have := successRate_le_one (R := R) θ
      have := failureOdds_nonneg (R := R) θ
      nlinarith) T θ₀
  have e : c * T * U₀ = κ * J₀ ^ 2 / R.card * T * U₀ := rfl
  refine ⟨h1, hmono.trans h1, fun hη0 hT => (hmono.trans h1).trans ?_⟩
  have hκpos : 0 < κ := by
    have : 0 < η / n ^ 2 := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    rw [hκ, sub_pos]; exact exp_lt_one_iff.2 (by linarith)
  have hJ₀pos : 0 < J₀ := by
    rw [hJ₀, hJinv θ₀]; exact one_div_pos.2 (by linarith)
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hcpos : 0 < c := div_pos (mul_pos hκpos (by positivity)) (by linarith)
  have hden : 0 < 1 + c * T * U₀ := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have e : R.card * (1 + c * T * U₀) = R.card + κ * J₀ ^ 2 * T * U₀ := by
    rw [hc]; field_simp
  rw [e]
  nlinarith [mul_pos (mul_pos (mul_pos hκpos (pow_pos hJ₀pos 2)) (by linarith : (0 : ℝ) < T))
    (by linarith : (0 : ℝ) < R.card)]

/-- **With batches of $n$ independent answers of the policy, a step size $\eta \ge 0$ and a factor
$m$ with $m \bar r (1 - \bar r) \le 1/2$, the expected failure odds after $T$ steps are at least
$U_0 / (1 + n (e^\eta - 1) T U_0)$.** One problem has a finite set $Y$ of answers, of which those in
$R$ are right: a checker without errors gives the reward $r(y) = 1$ for $y \in R$ and $r(y) = 0$
otherwise. A tabular softmax policy has one logit $\theta(y)$ per answer and samples $y$ with
probability $\pi_\theta(y) = e^{\theta(y)} / \sum_{y'} e^{\theta(y')}$; its success rate is
$J(\theta) = \sum_{y \in R} \pi_\theta(y)$ and its failure odds are $U(\theta) = (1 - J(\theta)) /
J(\theta)$, with $U = 0$ if $J = 0$. A batch $b_1, \dots, b_n$ of answers, with mean reward $\bar
r = \frac{1}{n} \sum_i r(b_i)$, gives the step of policy gradient with the batch mean as baseline

$$\theta'(y) = \theta(y) + \frac{\eta}{n} \sum_{i=1}^{n} m\, (r(b_i) - \bar r)\,
  \bigl(1[b_i = y] - \pi_\theta(y)\bigr),$$

with step size $\eta$ and a factor $m$; $m = 1$ is the plain mean baseline, and
$m = 1 / \sqrt{s^2 + \varepsilon}$, with $s^2 = \frac{1}{n} \sum_i (r(b_i) - \bar r)^2$, is the
normalization of group-relative policy optimization. Here each batch consists of $n$ independent
answers of the current policy, $\eta \ge 0$, and the factor $m$ may depend on the batch, with
$m\, \bar r (1 - \bar r) \le 1/2$ for every batch; this holds for $m = 1$ and for the normalization
with $\varepsilon \ge 0$. Each step uses a new batch drawn given the current logits, and
$\mathbb{E} U_T$ is the expected failure odds after $T$ steps from the logits $\theta_0$, with
$J_0 = J(\theta_0)$ and $U_0 = U(\theta_0)$. Then for every $T$,

$$\mathbb{E} U_T \ge \frac{U_0}{1 + n (e^{\eta} - 1) T U_0}.$$

Source: derived here. Group-relative policy optimization, whose advantages are the rewards of a
group of answers centered by their mean and divided by their standard deviation, is from Z. Shao, P.
Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath:
Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint, 2024 (not read;
unverified). -/
theorem own_answers_lower (m : (Fin n → Y) → ℝ)
    (hm : ∀ b, m b * ((sampleMean fun j => reward R (b j)) *
      (1 - sampleMean fun j => reward R (b j))) ≤ 1 / 2)
    {η : ℝ} (hη : 0 ≤ η) (θ₀ : Y → ℝ) (T : ℕ) :
    failureOdds R θ₀ / (1 + n * (exp η - 1) * T * failureOdds R θ₀) ≤
      expectAfter policyWeight (centeredStep R η m) (failureOdds R) T θ₀ := by
  by_cases hcase : R.Nonempty ∧ ∃ y, y ∉ R
  swap
  · have h0 : failureOdds R θ₀ = 0 := by
      rw [failureOdds_eq]
      by_cases hR : R.Nonempty
      · have hW : sumWrong R θ₀ = 0 := by
          rw [sumWrong]
          refine sum_eq_zero fun y hy => ?_
          exact absurd ⟨hR, y, mem_compl.1 hy⟩ hcase
        rw [hW, zero_div]
      · rw [not_nonempty_iff_eq_empty.1 hR]; simp [sumRight]
    rw [h0, zero_div]
    exact expectAfter_nonneg policyWeight_nonneg failureOdds_nonneg T θ₀
  obtain ⟨hR, y₁, hy₁⟩ := hcase
  have hY : Nonempty Y := ⟨y₁⟩
  set C := n * (exp η - 1) with hC
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (by linarith [one_le_exp hη])
  have hUpos : ∀ θ, 0 < failureOdds R θ := fun θ => by
    rw [failureOdds_eq]; exact div_pos (sumWrong_pos hy₁ θ) (sumRight_pos hR θ)
  have hm' : ∀ b, m b * (meanReward R b * (1 - meanReward R b)) ≤ 1 / 2 := hm
  have claim : ∀ T θ, failureOdds R θ / (1 + C * T * failureOdds R θ) ≤
      expectAfter policyWeight (centeredStep R η m) (failureOdds R) T θ := by
    intro T
    induction T with
    | zero => intro θ; simp [expectAfter]
    | succ T ih =>
      intro θ
      have hw1 : ∑ b : Fin n → Y, policyWeight θ b = 1 := sum_pi_prod_eq_one (sum_softmax θ)
      have hwpos : ∀ b : Fin n → Y, 0 < policyWeight θ b := fun b =>
        prod_pos fun i _ => softmax_pos θ _
      set x : (Fin n → Y) → ℝ := fun b => 1 / failureOdds R (centeredStep R η m θ b) with hx
      have hx0 : ∀ b, 0 < x b := fun b => one_div_pos.2 (hUpos _)
      set M := ∑ b, policyWeight θ b * x b with hM
      have hM0 : 0 < M := sum_pos (fun b _ => mul_pos (hwpos b) (hx0 b)) univ_nonempty
      have hMle : M ≤ 1 / failureOdds R θ + C :=
        (own_step_lower hR hy₁ hm' hη θ).trans (by
          have := successRate_le_one (R := R) θ
          have : 0 ≤ exp η - 1 := by linarith [one_le_exp hη]
          have := Nat.cast_nonneg (α := ℝ) n
          rw [hC]; nlinarith)
      have ha : 0 ≤ C * T := mul_nonneg hC0 (Nat.cast_nonneg T)
      have hu := hUpos θ
      have hform : ∀ k u : ℝ, 0 < u → u / (1 + k * u) = 1 / (1 / u + k) := fun k u hu => by
        field_simp
      calc failureOdds R θ / (1 + C * ((T + 1 : ℕ) : ℝ) * failureOdds R θ)
          = 1 / (1 / failureOdds R θ + C + C * T) := by
            rw [hform _ _ hu]; push_cast; ring_nf
        _ ≤ 1 / (M + C * T) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = ∑ b, policyWeight θ b * (1 / (M + C * T) - (x b - M) / (M + C * T) ^ 2) := by
            have e : ∀ b : Fin n → Y, policyWeight θ b * (1 / (M + C * T) -
                (x b - M) / (M + C * T) ^ 2) = 1 / (M + C * T) * policyWeight θ b -
                  (policyWeight θ b * x b - M * policyWeight θ b) / (M + C * T) ^ 2 :=
              fun b => by ring
            rw [sum_congr rfl fun b _ => e b, sum_sub_distrib, ← mul_sum, hw1, ← sum_div,
              sum_sub_distrib, ← mul_sum, hw1, ← hM]
            ring
        _ ≤ ∑ b, policyWeight θ b * (1 / (x b + C * T)) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
              (one_div_add_ge ha (hx0 b) hM0) (hwpos b).le
        _ = ∑ b, policyWeight θ b * (failureOdds R (centeredStep R η m θ b) /
              (1 + C * T * failureOdds R (centeredStep R η m θ b))) := by
            refine sum_congr rfl fun b _ => ?_
            rw [hform _ _ (hUpos _)]
        _ ≤ ∑ b, policyWeight θ b *
              expectAfter policyWeight (centeredStep R η m) (failureOdds R) T
                (centeredStep R η m θ b) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _) (hwpos b).le
        _ = expectAfter policyWeight (centeredStep R η m) (failureOdds R) (T + 1) θ := rfl
  exact claim T θ₀

/-- **With batches of $n$ independent answers of a fixed law, a step size $\eta \ge 0$ and a factor
$m \ge 0$ that is at least $1$ on batches with a right and a wrong answer, the expected failure odds
after $T$ steps are at most $((1 - J_0)/\pi_{\theta_0}(a)) (1 - q (1 - e^{-\eta/n^2}))^T$, for a
right answer $a$ that a batch contains together with a wrong answer with probability $q$.** One
problem has a finite set $Y$ of answers, of which those in $R$ are right: a checker without errors
gives the reward $r(y) = 1$ for $y \in R$ and $r(y) = 0$ otherwise. A tabular softmax policy has one
logit $\theta(y)$ per answer and samples $y$ with probability $\pi_\theta(y) = e^{\theta(y)} /
\sum_{y'} e^{\theta(y')}$; its success rate is $J(\theta) = \sum_{y \in R} \pi_\theta(y)$ and its
failure odds are $U(\theta) = (1 - J(\theta)) / J(\theta)$. A batch $b_1, \dots, b_n$ of answers,
with mean reward $\bar r = \frac{1}{n} \sum_i r(b_i)$, gives the step of policy gradient with the
batch mean as baseline

$$\theta'(y) = \theta(y) + \frac{\eta}{n} \sum_{i=1}^{n} m\, (r(b_i) - \bar r)\,
  \bigl(1[b_i = y] - \pi_\theta(y)\bigr),$$

with step size $\eta$ and a factor $m$; $m = 1$ is the plain mean baseline, and
$m = 1 / \sqrt{s^2 + \varepsilon}$, with $s^2 = \frac{1}{n} \sum_i (r(b_i) - \bar r)^2$, is the
normalization of group-relative policy optimization. Here each batch consists of $n$ independent
answers of a fixed law $\mu$ on $Y$, for instance stored answers or answers of another model,
$\eta \ge 0$, and the factor $m$ may depend on the batch, with $m \ge 0$ always and $m \ge 1$ when
the batch has a right answer and a wrong one. Each step uses a new batch drawn given the current
logits, and $\mathbb{E} U_T$ is the expected failure odds after $T$ steps from the logits
$\theta_0$, with $J_0 = J(\theta_0)$ and $U_0 = U(\theta_0)$. Let $a \in R$ and let $q$ be the
probability that a batch contains $a$ and a wrong answer. Then for every $T$,

$$\mathbb{E} U_T \le \frac{1 - J_0}{\pi_{\theta_0}(a)} \bigl(1 - q (1 - e^{-\eta / n^2})\bigr)^T.$$

Source: derived here. Group-relative policy optimization, whose advantages are the rewards of a
group of answers centered by their mean and divided by their standard deviation, is from Z. Shao, P.
Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath:
Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint, 2024 (not read;
unverified). -/
theorem stored_answers_upper (μ : Y → ℝ) (hμ0 : ∀ y, 0 ≤ μ y) (hμ1 : ∑ y, μ y = 1) {a : Y}
    (ha : a ∈ R) (m : (Fin n → Y) → ℝ) (hm0 : ∀ b, 0 ≤ m b)
    (hm1 : ∀ b, (∃ i, b i ∈ R) → (∃ i, b i ∉ R) → 1 ≤ m b) {η : ℝ} (hη : 0 ≤ η)
    (θ₀ : Y → ℝ) (T : ℕ) :
    expectAfter (fun _ b => ∏ i, μ (b i)) (centeredStep R η m) (failureOdds R) T θ₀ ≤
      (1 - successRate R θ₀) / softmax θ₀ a *
        (1 - (∑ b : Fin n → Y, (∏ i, μ (b i)) *
          (if (∃ i, b i = a) ∧ ∃ i, b i ∉ R then 1 else 0)) * (1 - exp (-(η / n ^ 2)))) ^ T := by
  have hY : Nonempty Y := ⟨a⟩
  have hR : R.Nonempty := ⟨a, ha⟩
  set w : (Y → ℝ) → (Fin n → Y) → ℝ := fun _ b => ∏ i, μ (b i) with hw
  have hw0 : ∀ θ b, 0 ≤ w θ b := fun θ b => prod_nonneg fun i _ => hμ0 _
  have hw1 : ∑ b : Fin n → Y, (∏ i, μ (b i)) = 1 := sum_pi_prod_eq_one hμ1
  set g : (Fin n → Y) → ℝ := fun b => if (∃ i, b i = a) ∧ ∃ i, b i ∉ R then 1 else 0 with hg
  set q := ∑ b : Fin n → Y, (∏ i, μ (b i)) * g b with hq
  set κ := 1 - exp (-(η / n ^ 2)) with hκ
  have hκ0 : 0 ≤ κ := by
    rw [hκ, sub_nonneg]
    have : 0 ≤ η / n ^ 2 := by positivity
    exact exp_le_one_iff.2 (by linarith)
  have hκ1 : κ ≤ 1 := by rw [hκ]; linarith [exp_pos (-(η / n ^ 2))]
  have hg0 : ∀ b, 0 ≤ g b := fun b => by simp only [hg]; split_ifs <;> norm_num
  have hg1 : ∀ b, g b ≤ 1 := fun b => by simp only [hg]; split_ifs <;> norm_num
  have hq0 : 0 ≤ q := sum_nonneg fun b _ => mul_nonneg (prod_nonneg fun i _ => hμ0 _) (hg0 b)
  have hq1 : q ≤ 1 := by
    rw [← hw1]
    exact sum_le_sum fun b _ => mul_le_of_le_one_right (prod_nonneg fun i _ => hμ0 _) (hg1 b)
  set ρ := 1 - q * κ with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ]; nlinarith
  -- the potential `Φ = W / exp (θ a)`
  set Φ : (Y → ℝ) → ℝ := fun θ => sumWrong R θ / exp (θ a) with hΦ
  have hUΦ : ∀ θ, failureOdds R θ ≤ Φ θ := fun θ => by
    rw [failureOdds_eq]
    exact div_le_div_of_nonneg_left (sumWrong_nonneg θ) (exp_pos _)
      (single_le_sum (f := fun y => exp (θ y)) (fun _ _ => (exp_pos _).le) ha)
  have hΦ0 : ∀ θ, 0 ≤ Φ θ := fun θ => div_nonneg (sumWrong_nonneg θ) (exp_pos _).le
  have hΦstep : ∀ θ b, Φ (centeredStep R η m θ b) ≤ Φ θ * (1 - κ * g b) := by
    intro θ b
    have hr := step_right (R := R) hη (hm0 b) θ b
    have hwr := step_wrong (R := R) hη (hm0 b) θ b
    have hW := sumWrong_le (R := R) hwr
    by_cases hb : (∃ i, b i = a) ∧ ∃ i, b i ∉ R
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hb
      have hgb : g b = 1 := by
        simp only [hg]; exact ite_eq_left_iff.2 fun h => absurd ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ h
      have hgood := step_good hη (hm1 b ⟨i, hi ▸ ha⟩ ⟨j, hj⟩) θ (hi ▸ ha : b i ∈ R) hj
      rw [hi] at hgood
      rw [hgb, mul_one, hκ, sub_sub_cancel]
      simp only [hΦ]
      unfold centeredStep
      calc sumWrong R (pgStep η θ b fun i => m b * centered R b i) /
            exp (pgStep η θ b (fun i => m b * centered R b i) a)
          ≤ sumWrong R θ / exp (θ a + η / n ^ 2) :=
            div_le_div₀ (sumWrong_nonneg θ) hW (exp_pos _) (exp_le_exp.2 hgood)
        _ = sumWrong R θ / exp (θ a) * exp (-(η / n ^ 2)) := by
            rw [exp_add, exp_neg]; field_simp
    · have hgb : g b = 0 := by simp only [hg]; exact ite_eq_right_iff.2 fun h => absurd h hb
      rw [hgb, mul_zero, sub_zero, mul_one]
      simp only [hΦ]
      unfold centeredStep
      exact div_le_div₀ (sumWrong_nonneg θ) hW (exp_pos _) (exp_le_exp.2 (hr a ha))
  have claim : ∀ T θ, expectAfter w (centeredStep R η m) Φ T θ ≤ Φ θ * ρ ^ T := by
    intro T
    induction T with
    | zero => intro θ; simp [expectAfter]
    | succ T ih =>
      intro θ
      calc expectAfter w (centeredStep R η m) Φ (T + 1) θ
          = ∑ b, w θ b * expectAfter w (centeredStep R η m) Φ T (centeredStep R η m θ b) := rfl
        _ ≤ ∑ b, w θ b * (Φ θ * (1 - κ * g b) * ρ ^ T) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ((ih _).trans
              (mul_le_mul_of_nonneg_right (hΦstep θ b) (pow_nonneg hρ0 T))) (hw0 θ b)
        _ = Φ θ * ρ ^ T * (∑ b, w θ b - κ * ∑ b, w θ b * g b) := by
            rw [mul_sum (s := univ) (a := κ), ← sum_sub_distrib, mul_sum]
            exact sum_congr rfl fun b _ => by ring
        _ = Φ θ * ρ ^ (T + 1) := by
            simp only [hw]
            rw [hw1, ← hq, pow_succ, hρ]
            ring
  have hΦ₀ : Φ θ₀ = (1 - successRate R θ₀) / softmax θ₀ a := by
    simp only [hΦ]
    have hZ : 0 < sumRight R θ₀ + sumWrong R θ₀ := by rw [← sum_exp_eq]; exact sum_exp_pos θ₀
    rw [successRate_eq, softmax, sum_exp_eq (R := R)]
    field_simp
    ring
  calc expectAfter (fun _ b => ∏ i, μ (b i)) (centeredStep R η m) (failureOdds R) T θ₀
      ≤ expectAfter w (centeredStep R η m) Φ T θ₀ := expectAfter_mono hw0 hUΦ T θ₀
    _ ≤ Φ θ₀ * ρ ^ T := claim T θ₀
    _ = _ := by rw [hΦ₀]

/-- **With $n \ge 2$, a nonempty set of right answers, one stored wrong answer and $n - 1$
independent answers of the policy in every batch, a step size $\eta \ge 0$ and a factor $m \ge 0$
that is at least $1$ on batches with a right and a wrong answer, the expected failure odds after $T$
steps are at most $U_0 (1 - (1 - e^{-\eta/n^2}) J_0/|R|)^T$.** One problem has a finite set $Y$ of
answers, of which those in $R$ are right: a checker without errors gives the reward $r(y) = 1$ for
$y \in R$ and $r(y) = 0$ otherwise. A tabular softmax policy has one logit $\theta(y)$ per answer
and samples $y$ with probability $\pi_\theta(y) = e^{\theta(y)} / \sum_{y'} e^{\theta(y')}$; its
success rate is $J(\theta) = \sum_{y \in R} \pi_\theta(y)$ and its failure odds are $U(\theta) =
(1 - J(\theta)) / J(\theta)$. A batch $b_1, \dots, b_n$ of answers, with mean reward $\bar r =
\frac{1}{n} \sum_i r(b_i)$, gives the step of policy gradient with the batch mean as baseline

$$\theta'(y) = \theta(y) + \frac{\eta}{n} \sum_{i=1}^{n} m\, (r(b_i) - \bar r)\,
  \bigl(1[b_i = y] - \pi_\theta(y)\bigr),$$

with step size $\eta$ and a factor $m$; $m = 1$ is the plain mean baseline, and
$m = 1 / \sqrt{s^2 + \varepsilon}$, with $s^2 = \frac{1}{n} \sum_i (r(b_i) - \bar r)^2$, is the
normalization of group-relative policy optimization. Here $n \ge 2$, $R$ is not empty, the first
answer of every batch is a fixed wrong answer $z \notin R$ and the other $n - 1$ are independent
answers of the current policy, $\eta \ge 0$, and the factor $m$ may depend on the batch, with
$m \ge 0$ always and $m \ge 1$ when the batch has a right answer and a wrong one. Each step uses a
new batch drawn given the current logits, and $\mathbb{E} U_T$ is the expected failure odds after
$T$ steps from the logits $\theta_0$, with $J_0 = J(\theta_0)$ and $U_0 = U(\theta_0)$. Then for
every $T$,

$$\mathbb{E} U_T \le U_0 \Bigl(1 - \frac{(1 - e^{-\eta / n^2}) J_0}{|R|}\Bigr)^T.$$

Source: derived here. Group-relative policy optimization, whose advantages are the rewards of a
group of answers centered by their mean and divided by their standard deviation, is from Z. Shao, P.
Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath:
Pushing the Limits of Mathematical Reasoning in Open Language Models*, preprint, 2024 (not read;
unverified). -/
theorem stored_failure_upper (hn : 2 ≤ n) (hR : R.Nonempty) {z : Y} (hz : z ∉ R)
    (m : (Fin n → Y) → ℝ) (hm0 : ∀ b, 0 ≤ m b)
    (hm1 : ∀ b, (∃ i, b i ∈ R) → (∃ i, b i ∉ R) → 1 ≤ m b) {η : ℝ} (hη : 0 ≤ η)
    (θ₀ : Y → ℝ) (T : ℕ) :
    expectAfter (storedFailureWeight z) (centeredStep R η m) (failureOdds R) T θ₀ ≤
      failureOdds R θ₀ * (1 - (1 - exp (-(η / n ^ 2))) * successRate R θ₀ / R.card) ^ T := by
  obtain ⟨y₀, hy₀⟩ := hR
  have hY : Nonempty Y := ⟨y₀⟩
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set J₀ := successRate R θ₀ with hJ₀
  set κ := 1 - exp (-(η / n ^ 2)) with hκ
  set c := κ * J₀ / R.card with hc
  have hκ0 : 0 ≤ κ := by
    have : 0 ≤ η / n ^ 2 := by positivity
    rw [hκ, sub_nonneg]; exact exp_le_one_iff.2 (by linarith)
  have hκ1 : κ ≤ 1 := by rw [hκ]; linarith [exp_pos (-(η / n ^ 2))]
  have hcard : (1 : ℝ) ≤ R.card := by exact_mod_cast card_pos.2 ⟨y₀, hy₀⟩
  have hJ₀0 : 0 ≤ J₀ := successRate_nonneg θ₀
  have hJ₀1 : J₀ ≤ 1 := successRate_le_one θ₀
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by linarith)]
    nlinarith [mul_le_mul hκ1 hJ₀1 hJ₀0 zero_le_one]
  -- the laws of the answers of a batch
  set p : (Y → ℝ) → Fin n → Y → ℝ := fun θ i y =>
    if (i : ℕ) = 0 then (if y = z then 1 else 0) else softmax θ y with hpdef
  have hp : ∀ θ i, ∑ y, p θ i y = 1 := fun θ i => by
    by_cases h : (i : ℕ) = 0
    · simp [hpdef, h]
    · simp [hpdef, h, sum_softmax]
  have hp0 : ∀ θ i y, 0 ≤ p θ i y := fun θ i y => by
    simp only [hpdef]
    split_ifs
    · norm_num
    · norm_num
    · exact (softmax_pos θ y).le
  have hw : ∀ θ (b : Fin n → Y), storedFailureWeight z θ b = ∏ i, p θ i (b i) := fun θ b => rfl
  have hw0 : ∀ θ b, 0 ≤ storedFailureWeight z θ b := fun θ b => by
    rw [hw]; exact prod_nonneg fun i _ => hp0 θ i _
  -- one step
  have hone : ∀ θ, J₀ ≤ successRate R θ →
      ∑ b, storedFailureWeight z θ b * failureOdds R (centeredStep R η m θ b) ≤
        failureOdds R θ * (1 - c) := by
    intro θ hJ
    set U := failureOdds R θ with hU
    set J := successRate R θ with hJdef
    have hJ0 : 0 < J := by
      rw [hJdef, successRate_eq]
      have := sumRight_pos (R := R) ⟨y₀, hy₀⟩ θ
      exact div_pos this (by linarith [sumWrong_nonneg (R := R) θ])
    have hU0 : 0 ≤ U := failureOdds_nonneg θ
    set F : Y → ℝ := fun y => reward R y * (softmax θ y / J) with hF
    set H : Y → ℝ := fun y => if y = z then 1 else 0 with hH
    have hpt : ∀ b, failureOdds R (centeredStep R η m θ b) ≤
        U - U * κ * (H (b i0) * F (b i1)) := by
      intro b
      by_cases h : b i0 = z ∧ b i1 ∈ R
      · have hz0 : b i0 ∉ R := h.1 ▸ hz
        have hg := failureOdds_good (step_right hη (hm0 b) θ b) (step_wrong hη (hm0 b) θ b) h.2
          (div_nonneg hη (by positivity)) (step_good hη (hm1 b ⟨i1, h.2⟩ ⟨i0, hz0⟩) θ h.2 hz0)
        rw [exp_div_sumRight hY] at hg
        have : H (b i0) * F (b i1) = softmax θ (b i1) / J := by
          simp [hH, hF, reward, h.1, h.2]
        rw [this]
        unfold centeredStep
        linarith
      · have : H (b i0) * F (b i1) = 0 := by
          by_cases h0 : b i0 = z
          · have h1 : b i1 ∉ R := fun h1 => h ⟨h0, h1⟩
            simp [hF, reward, h1]
          · simp [hH, h0]
        rw [this, mul_zero, sub_zero]
        exact failureOdds_le ⟨y₀, hy₀⟩ (step_right hη (hm0 b) θ b) (step_wrong hη (hm0 b) θ b)
    have hw1 : ∑ b : Fin n → Y, storedFailureWeight z θ b = 1 := sum_prod_laws_eq_one (p θ) (hp θ)
    have hsum : ∑ b, storedFailureWeight z θ b * (U - U * κ * (H (b i0) * F (b i1))) =
        U - U * κ * ((∑ y, p θ i0 y * H y) * ∑ y, p θ i1 y * F y) := by
      rw [← sum_prod_laws_mul_mul (p θ) (hp θ) hi H F]
      simp only [mul_sub, sum_sub_distrib]
      rw [← sum_mul, hw1, one_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun b _ => ?_
      rw [hw]
      ring
    have hH1 : ∑ y, p θ i0 y * H y = 1 := by
      simp [hpdef, hH, i0]
    set S := ∑ y ∈ R, softmax θ y ^ 2 with hS
    have hF1 : ∑ y, p θ i1 y * F y = S / J := by
      have : ∀ y, p θ i1 y = softmax θ y := fun y => by simp [hpdef, i1]
      simp only [this, hF, reward, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
      rw [sum_ite_mem, univ_inter, hS, sum_div]
      exact sum_congr rfl fun y _ => by ring
    have hCS : J ^ 2 ≤ R.card * S := sq_sum_le_card_mul_sum_sq
    have hSJ : J / R.card ≤ S / J := by
      rw [div_le_div_iff₀ (by linarith) hJ0]
      nlinarith
    calc ∑ b, storedFailureWeight z θ b * failureOdds R (centeredStep R η m θ b)
        ≤ ∑ b, storedFailureWeight z θ b * (U - U * κ * (H (b i0) * F (b i1))) :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hpt b) (hw0 θ b)
      _ = U - U * κ * (S / J) := by rw [hsum, hH1, hF1, one_mul]
      _ ≤ U - U * κ * (J₀ / R.card) := by
          have : J₀ / R.card ≤ S / J :=
            (div_le_div_of_nonneg_right hJ (by linarith)).trans hSJ
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hU0 hκ0)]
      _ = U * (1 - c) := by rw [hc]; ring
  -- the induction
  have claim : ∀ T θ, J₀ ≤ successRate R θ →
      expectAfter (storedFailureWeight z) (centeredStep R η m) (failureOdds R) T θ ≤
        failureOdds R θ * (1 - c) ^ T := by
    intro T
    induction T with
    | zero => intro θ _; simp [expectAfter]
    | succ T ih =>
      intro θ hθ
      calc expectAfter (storedFailureWeight z) (centeredStep R η m) (failureOdds R) (T + 1) θ
          = ∑ b, storedFailureWeight z θ b *
              expectAfter (storedFailureWeight z) (centeredStep R η m) (failureOdds R) T
                (centeredStep R η m θ b) := rfl
        _ ≤ ∑ b, storedFailureWeight z θ b *
              (failureOdds R (centeredStep R η m θ b) * (1 - c) ^ T) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih _ (hθ.trans
              (successRate_le (step_right hη (hm0 b) θ b) (step_wrong hη (hm0 b) θ b))))
              (hw0 θ b)
        _ = (1 - c) ^ T *
              ∑ b, storedFailureWeight z θ b * failureOdds R (centeredStep R η m θ b) := by
            rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        _ ≤ (1 - c) ^ T * (failureOdds R θ * (1 - c)) :=
            mul_le_mul_of_nonneg_left (hone θ hθ) (pow_nonneg (by linarith) T)
        _ = failureOdds R θ * (1 - c) ^ (T + 1) := by ring
  exact claim T θ₀ le_rfl

end Cslib.MachineLearning.VerifiableRewards.CenteredBatchUpdates
