/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# A threshold on the score of a judge that bounds the rate of accepted wrong answers

A judge gives a score to every answer, and the answers with a score above a threshold are accepted.
After an acceptance one learns whether the answer was wrong. The answers, the judge and the
difficulty may change over time in any way. The threshold is moved after every round: up by
$\eta (1 - \alpha) \ge 0$ after an accepted wrong answer, down by $\eta \alpha \ge 0$ otherwise,
and not below $0$. Only the accepted answers must be checked, and nothing is assumed of the judge
except that its scores are at most $1$.

## Results

* `acceptance_threshold`: for every sequence of scores at most $1$ and every sequence of truths,
  with a step $\eta > 0$, a target $0 \le \alpha \le 1$ and an initial threshold $q_0 \le 1$, the
  threshold stays at most $1 + \eta (1 - \alpha)$, and the number of accepted wrong answers in $T$
  rounds is at most $\alpha T + (1 - q_0)/\eta + 1 - \alpha$. If moreover $q_0 \ge 0$, the rate of
  accepted wrong answers in the first $T \ge 1$ rounds is at most $\alpha + (1 + \eta)/(\eta T)$.
  When $q_t \ge 1$ nothing is accepted, because the scores are at most $1$, so the threshold cannot
  rise further.
* `no_right_answer_accepted`: with $q_0 \ge 0$, if the judge gives every right answer a score at
  most $0$, no right answer is ever accepted.

The guarantee is on errors only: a bad judge can lead to the rejection of every right answer while
the rate of accepted wrong answers stays controlled, as the second theorem shows. The bounds hold
for each sequence, not on average. For a fixed $\eta$ the excess of the rate above $\alpha$ is at
most of the order of $1/T$; a large $\eta$ makes the bound $(1 + \eta)/(\eta T)$ smaller, but the
threshold then moves by up to $\eta$ in one round.

## Implementation notes

The scores form a sequence `s : ℕ → ℝ` and the truths a sequence `wrong : ℕ → Bool`, with `true`
for a wrong answer. `threshold η α q₀ s wrong t` is the threshold before the round `t`, and
`acceptedWrong η α q₀ s wrong t` is $e_t$. Sequences that depend on the past are covered, since the
statements hold for every pair of sequences. The proof telescopes
$\eta (e_t - \alpha) \le q_{t+1} - q_t$.

## References

* I. Gibbs and E. J. Candès, *Adaptive Conformal Inference Under Distribution Shift*, NeurIPS 2021,
  Proposition 4.1 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.AcceptanceThreshold

open Finset

/-! ### Definitions -/

/-- **Threshold moved by the accepted wrong answers.** For real numbers $\eta$, $\alpha$ and $q_0$,
scores $s_t$ and the truths of the answers of the rounds $t = 0, 1, \dots$ (wrong or right), the
threshold is $q_0$ before round $0$ and $q_{t+1} = \max(0, q_t + \eta (e_t - \alpha))$, where $e_t =
1$ if the answer of round $t$ is accepted, $s_t > q_t$, and wrong, and $e_t = 0$ otherwise.

Source: the update of adaptive conformal inference of I. Gibbs and E. J. Candès, *Adaptive Conformal
Inference Under Distribution Shift*, NeurIPS 2021, Proposition 4.1 (not read; unverified), here with
a floor at $0$ and with an error counted only for an accepted answer. -/
noncomputable def threshold (η α q₀ : ℝ) (s : ℕ → ℝ) (wrong : ℕ → Bool) : ℕ → ℝ
  | 0 => q₀
  | t + 1 => max 0 (threshold η α q₀ s wrong t + η *
      ((if threshold η α q₀ s wrong t < s t ∧ wrong t = true then 1 else 0) - α))

/-- **Indicator of an accepted wrong answer.** For real numbers $\eta$, $\alpha$ and $q_0$, scores
$s_t$ and the truths of the answers of the rounds $t = 0, 1, \dots$ (wrong or right), $e_t = 1$ if
$s_t > q_t$ and the answer of round $t$ is wrong, and $e_t = 0$ otherwise, where $q_0$ is the first
threshold and $q_{t+1} = \max(0, q_t + \eta (e_t - \alpha))$.

Source: introduced here as notation. -/
noncomputable def acceptedWrong (η α q₀ : ℝ) (s : ℕ → ℝ) (wrong : ℕ → Bool) (t : ℕ) : ℝ :=
  if threshold η α q₀ s wrong t < s t ∧ wrong t = true then 1 else 0

/-! ### Helpers -/

variable {η α q₀ : ℝ} {s : ℕ → ℝ} {wrong : ℕ → Bool}

private lemma threshold_succ (t : ℕ) :
    threshold η α q₀ s wrong (t + 1) =
      max 0 (threshold η α q₀ s wrong t + η * (acceptedWrong η α q₀ s wrong t - α)) :=
  rfl

private lemma acceptedWrong_nonneg (t : ℕ) : 0 ≤ acceptedWrong η α q₀ s wrong t := by
  unfold acceptedWrong; split_ifs <;> norm_num

private lemma acceptedWrong_le_one (t : ℕ) : acceptedWrong η α q₀ s wrong t ≤ 1 := by
  unfold acceptedWrong; split_ifs <;> norm_num

-- The telescoping step: `η (e_t - α) ≤ q_{t+1} - q_t`, summed over the first `T` rounds.
private lemma sum_le_sub (T : ℕ) :
    ∑ t ∈ range T, η * (acceptedWrong η α q₀ s wrong t - α) ≤
      threshold η α q₀ s wrong T - q₀ := by
  have h : ∀ t, η * (acceptedWrong η α q₀ s wrong t - α) ≤
      threshold η α q₀ s wrong (t + 1) - threshold η α q₀ s wrong t := fun t => by
    rw [threshold_succ]
    linarith [le_max_right 0
      (threshold η α q₀ s wrong t + η * (acceptedWrong η α q₀ s wrong t - α))]
  calc ∑ t ∈ range T, η * (acceptedWrong η α q₀ s wrong t - α)
      ≤ ∑ t ∈ range T, (threshold η α q₀ s wrong (t + 1) - threshold η α q₀ s wrong t) :=
        sum_le_sum fun t _ => h t
    _ = threshold η α q₀ s wrong T - q₀ := sum_range_sub (threshold η α q₀ s wrong) T

/-! ### The theorems -/

/-- **For $\eta > 0$, $0 \le \alpha \le 1$ and every sequence of answers with scores at most $1$,
raising the threshold by $\eta (1 - \alpha)$ after every accepted wrong answer and lowering it by
$\eta \alpha$ otherwise, but not below $0$, from a start in $[0, 1]$, keeps the rate of accepted
wrong answers in $T \ge 1$ rounds at most $\alpha + (1 + \eta)/(\eta T)$.** In each round $t = 0, 1,
\dots$ a judge gives the answer a score $s_t$, and the answer is accepted when $s_t > q_t$, where
$q_t$ is the current threshold. After an acceptance one learns whether the answer is wrong; $e_t =
1$ if the answer of the round $t$ is accepted and wrong, and $e_t = 0$ otherwise. The threshold
starts at $q_0$ and moves by $q_{t+1} = \max(0, q_t + \eta (e_t - \alpha))$: it rises by $\eta (1 -
\alpha)$ after an accepted wrong answer and falls by $\eta \alpha$ otherwise, without going below
$0$. The learner needs the truth of an answer only after it has accepted it, and the scores and the
truths may be any sequences; they may depend on the past in any way. Let $\eta > 0$, $0 \le \alpha
\le 1$, $q_0 \le 1$, and let every score be at most $1$. Then:

1. $q_t \le 1 + \eta (1 - \alpha)$ for every $t$;
2. for every $T$, the number of accepted wrong answers in the first $T$ rounds satisfies
   $\sum_{t < T} e_t \le \alpha T + (1 - q_0)/\eta + 1 - \alpha$;
3. if moreover $q_0 \ge 0$, then for every $T \ge 1$ the rate of accepted wrong answers satisfies
   $\frac{1}{T} \sum_{t < T} e_t \le \alpha + (1 + \eta)/(\eta T)$.

Source: derived here, as a one-sided variant, with a floor at $0$ and errors that are seen only
after an acceptance, of a known guarantee for a threshold moved in the same way: I. Gibbs and E. J.
Candès, *Adaptive Conformal Inference Under Distribution Shift*, NeurIPS 2021, Proposition 4.1 (not
read; unverified). -/
theorem acceptance_threshold (hη : 0 < η) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq₀ : q₀ ≤ 1)
    (s : ℕ → ℝ) (hs : ∀ t, s t ≤ 1) (wrong : ℕ → Bool) :
    (∀ t, threshold η α q₀ s wrong t ≤ 1 + η * (1 - α)) ∧
    (∀ T : ℕ, ∑ t ∈ range T, acceptedWrong η α q₀ s wrong t ≤
      α * T + (1 - q₀) / η + (1 - α)) ∧
    (0 ≤ q₀ → ∀ T : ℕ, 1 ≤ T →
      (∑ t ∈ range T, acceptedWrong η α q₀ s wrong t) / T ≤ α + (1 + η) / (η * T)) := by
  have hb : 0 ≤ η * (1 - α) := mul_nonneg hη.le (by linarith)
  have hup : ∀ t, threshold η α q₀ s wrong t ≤ 1 + η * (1 - α) := by
    intro t
    induction t with
    | zero => change q₀ ≤ _; linarith
    | succ t ih =>
      rw [threshold_succ]
      refine max_le (by linarith) ?_
      by_cases hq : 1 ≤ threshold η α q₀ s wrong t
      · have he : acceptedWrong η α q₀ s wrong t = 0 := by
          unfold acceptedWrong
          rw [ite_eq_right_iff]
          intro h
          exact absurd h.1 (not_lt.2 ((hs t).trans hq))
        rw [he]
        nlinarith
      · have := acceptedWrong_le_one (η := η) (α := α) (q₀ := q₀) (s := s) (wrong := wrong) t
        push Not at hq
        nlinarith
  have hsum : ∀ T : ℕ, ∑ t ∈ range T, acceptedWrong η α q₀ s wrong t ≤
      α * T + (1 - q₀) / η + (1 - α) := by
    intro T
    have h1 := sum_le_sub (η := η) (α := α) (q₀ := q₀) (s := s) (wrong := wrong) T
    have h2 := hup T
    rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h1
    have h3 : η * (∑ t ∈ range T, acceptedWrong η α q₀ s wrong t - T * α) ≤
        1 + η * (1 - α) - q₀ := by linarith
    have h4 : ∑ t ∈ range T, acceptedWrong η α q₀ s wrong t - T * α ≤
        (1 + η * (1 - α) - q₀) / η := by
      rw [le_div_iff₀ hη]; linarith
    have h5 : (1 + η * (1 - α) - q₀) / η = (1 - q₀) / η + (1 - α) := by
      field_simp
      ring
    linarith
  refine ⟨hup, hsum, fun hq0 T hT => ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [div_le_iff₀ hT']
  have h := hsum T
  have h6 : (1 - q₀) / η + (1 - α) ≤ (1 + η) / η := by
    rw [div_add' _ _ _ hη.ne', div_le_div_iff_of_pos_right hη]
    nlinarith
  calc ∑ t ∈ range T, acceptedWrong η α q₀ s wrong t ≤ α * T + (1 + η) / η := by linarith
    _ = (α + (1 + η) / (η * T)) * T := by field_simp

/-- **If the first threshold is nonnegative and the judge gives every right answer a score at most
$0$, no right answer is ever accepted.** In each round $t = 0, 1, \dots$ a judge gives the answer a
score $s_t$, and the answer is accepted when $s_t > q_t$, where $q_t$ is the current threshold.
After an acceptance one learns whether the answer is wrong; $e_t = 1$ if the answer of the round $t$
is accepted and wrong, and $e_t = 0$ otherwise. The threshold starts at $q_0$ and moves by
$q_{t+1} = \max(0, q_t + \eta (e_t - \alpha))$: it rises by $\eta (1 - \alpha)$ after an accepted
wrong answer and falls by $\eta \alpha$ otherwise, without going below $0$. The learner needs the
truth of an answer only after it has accepted it, and the scores and the truths may be any
sequences; they may depend on the past in any way. Let $q_0 \ge 0$, and let every right answer have
a score at most $0$, for instance $1$ for the wrong answers and $0$ for the right ones. Then for
every $\eta$ and $\alpha$, no right answer is accepted in any round.

Source: derived here. -/
theorem no_right_answer_accepted (hq₀ : 0 ≤ q₀) (s : ℕ → ℝ) (wrong : ℕ → Bool)
    (hs : ∀ t, wrong t = false → s t ≤ 0) :
    ∀ t, ¬(threshold η α q₀ s wrong t < s t ∧ wrong t = false) := by
  have hnn : ∀ t, 0 ≤ threshold η α q₀ s wrong t := by
    intro t
    cases t with
    | zero => exact hq₀
    | succ t => exact le_max_left _ _
  rintro t ⟨hlt, hw⟩
  linarith [hs t hw, hnn t]

end Cslib.MachineLearning.VerifiableRewards.AcceptanceThreshold
