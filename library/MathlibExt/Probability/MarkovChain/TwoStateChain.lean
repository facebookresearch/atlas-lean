/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ErgodicMarkovChain
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Algebra.AffineRecurrenceConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The two-state Markov chain: closed form, limit, and changes made with a given probability

A Markov chain with two states, a first and a second, leaves the first state with probability `c`
and the second with probability `w`. Write `p_t` for the probability of the second state after `t`
steps from an initial law, so that `p_0` is the initial probability of the second state.

* `sum_mul_matPow_two_state`: for all `c` and `w`, `p_{t+1} = p_t (1 - w) + (1 - p_t) c` and
  `(c + w) p_t - c = (1 - c - w)^t ((c + w) p_0 - c)`; when `0 < c + w < 2`, `p_t` tends to
  `c/(c + w)` whatever the initial law; one more step raises `p_t` exactly when `(c + w) p_t < c`;
  when `c + w < 1` and `(c + w) p_0 < c` every step raises it, and when `c + w ≤ 1` and
  `(c + w) p_0 ≥ c` no step does.
* `tendsto_sum_mul_matPow_thinned`: let `c, w > 0` with `c + w < 2`, and `d, a ≤ 1` with
  `d + a > 0`. A two-state chain that leaves the first state with probability `d c` and the second
  with probability `a w` has the limit `dc/(dc + aw)` for the probability of the second state; it
  is larger than `c/(c + w)` exactly when `a < d`, and equal to `1` exactly when `a = 0`. For
  `d, a > 0`, a chain that leaves the first state with probability `d q` and the second with
  probability `a (1 - q)`, so that `0 ≤ q ≤ 1`, has the limit `dq/(dq + a(1 - q))`, smaller than
  `dc/(dc + aw)` exactly when `q w < c (1 - q)`.

When `c + w = 1`, `p_t` equals `c` from the first step on. When `c + w > 1` the factor `1 - c - w`
is negative and `p_t` changes sides of `c/(c + w)` at every step, unless it starts there; for
`c + w = 2` the two states are swapped at every step and there is no limit unless `p_0 = 1/2`. When
`c + w = 0` nothing changes and `p_t = p_0` (these remarks are not formalized).

**Reading: repeated revision of an answer.** A model answers a question, then reads its answer and
revises it, again and again, with no other memory of the question. The first state is "wrong" and
the second "right"; `c` is the probability that a revision corrects a wrong answer and `w` the
probability that it spoils a right one, the same at every round (in practice they may change). Then
`p_t` is the probability that the answer is right after `t` rounds; the model is not told whether
its answer is right. For `0 < c + w < 2` the limit `c/(c + w)` does not depend on the initial
accuracy, and for `w > 0` it depends only on the ratio `c/w`. For `0 < c + w < 1` every round helps
when `p_0` is below the limit, and none does otherwise. A checker flags a wrong answer with
probability `d` and a right one with probability `a`, independently of the revision, and only
flagged answers are revised: a wrong answer becomes right with probability `dc` and a right one
wrong with probability `aw`, the chain of the second theorem. Replacing a flagged answer by a fresh
one, right with probability `q` independently, gives the chain with `dq` and `a(1 - q)`; so with
the same checker, `d, a > 0`, revising beats drawing again in the long run exactly when
`q w < c (1 - q)`, that is, for `q < 1`, when `c/w > q/(1 - q)`. The comparison needs `d, a > 0`:
when `a = 0 < d` and `q > 0` both limits are `1`, and when `d = 0 < a` and `q < 1` both are `0`
(not formalized).

The step from `p_t` to `p_{t+1}` is one multiplication by the transition matrix. The quantity
`(c + w) p_t - c` is multiplied by `1 - c - w` at each step, and `p_t` follows the error-correction
update with gain `c + w` and target `c/(c + w)`, which converges when `0 < c + w < 2`. The
comparisons are inequalities between fractions.

## References

* J. Huang and others, *Large Language Models Cannot Self-Correct Reasoning Yet*, ICLR 2024
  (not read; unverified)
-/

@[expose] public section

open Filter Topology
open StochasticMatrix (Distribution)

namespace MathlibExt.Probability.TwoStateChain

-- The probability of the second state after `t + 1` steps, from that after `t` steps: one
-- step of the chain, `P^(t+1) = P^t P`, with the rows of `P^t` summing to `1`.
private theorem step_two_state (P : StochasticMatrix 1) (μ : Distribution 1) (t : ℕ) :
    ∑ i, μ.val i * P.matPow (t + 1) i 1 =
      (∑ i, μ.val i * P.matPow t i 1) * P.prob 1 1 +
        (1 - ∑ i, μ.val i * P.matPow t i 1) * P.prob 0 1 := by
  have hrow : ∀ i, P.matPow t i 0 = 1 - P.matPow t i 1 := fun i ↦ by
    have := P.matPow_row_sum t i
    rw [Fin.sum_univ_two] at this
    linarith
  have hμ : μ.val 0 + μ.val 1 = 1 := (Fin.sum_univ_two μ.val).symm.trans μ.sum_one
  simp only [P.matPow_add t 1, P.matPow_one, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Fin.succ_zero_eq_one, hrow] at hμ ⊢
  linear_combination (P.prob 0 1) * hμ


/-- **In a chain with two states that leaves the first with probability $c$ and the second with
probability $w$, let $p_t$ be the probability of the second state after $t$ steps:
$(c + w) p_t - c$ is multiplied by $1 - c - w$ at each step, $p_t$ tends to $c/(c + w)$ when
$0 < c + w < 2$, and one more step raises it exactly when $(c + w) p_t < c$.** Let $P$ be a
stochastic matrix on two states, a first and a second; let $c$ be its probability of moving from
the first state to the second and $w$ that of moving from the second to the first. Let $\mu$ be a
probability distribution on the two states, and write $p_t = \sum_i \mu(i) (P^t)_{i 2}$ for the
probability of the second state after $t$ steps of the chain started from $\mu$, where the index
$2$ is the second state; so $p_0 = \mu(2)$.

1. $p_{t+1} = p_t (1 - w) + (1 - p_t) c$ for every $t$.
2. $(c + w) p_t - c = (1 - c - w)^t ((c + w) p_0 - c)$ for every $t$.
3. If $0 < c + w < 2$, then $p_t$ tends to $c/(c + w)$ as $t \to \infty$.
4. For every $t$, $p_t < p_{t+1}$ exactly when $(c + w) p_t < c$.
5. If $c + w < 1$ and $(c + w) p_0 < c$, then $p_t < p_{t+1}$ for every $t$.
6. If $c + w \le 1$ and $(c + w) p_0 \ge c$, then $p_{t+1} \le p_t$ for every $t$.

For repeated revision of an answer, with the first state "wrong" and the second "right", $c$ the
probability that a revision corrects a wrong answer and $w$ the probability that it spoils a right
one, $p_t$ is the probability that the answer is right after $t$ rounds.

Source: derived here. Background: J. Huang and others, *Large Language Models Cannot Self-Correct
Reasoning Yet*, ICLR 2024 (not read; unverified). -/
theorem sum_mul_matPow_two_state (P : StochasticMatrix 1) (μ : Distribution 1) {c w : ℝ}
    (hc : P.prob 0 1 = c) (hw : P.prob 1 0 = w) {p : ℕ → ℝ}
    (hp : ∀ t, p t = ∑ i, μ.val i * P.matPow t i 1) :
    (∀ t, p (t + 1) = p t * (1 - w) + (1 - p t) * c) ∧
    (∀ t, (c + w) * p t - c = (1 - c - w) ^ t * ((c + w) * μ.val 1 - c)) ∧
    (0 < c + w → c + w < 2 → Tendsto p atTop (𝓝 (c / (c + w)))) ∧
    (∀ t, p t < p (t + 1) ↔ (c + w) * p t < c) ∧
    (c + w < 1 → (c + w) * μ.val 1 < c → ∀ t, p t < p (t + 1)) ∧
    (c + w ≤ 1 → c ≤ (c + w) * μ.val 1 → ∀ t, p (t + 1) ≤ p t) := by
  have h11 : P.prob 1 1 = 1 - w := by
    have := P.row_sum 1
    rw [Fin.sum_univ_two] at this
    linarith
  have hrec : ∀ t, p (t + 1) = p t * (1 - w) + (1 - p t) * c := fun t ↦ by
    rw [hp, hp, step_two_state, h11, hc]
  have hp0 : p 0 = μ.val 1 := by
    simp [hp, StochasticMatrix.matPow]
  -- The error `(c + w) p_t - c` follows the error-correction update with gain `c + w` and
  -- target `0`.
  have hclosed : ∀ t, (c + w) * p t - c = (1 - c - w) ^ t * ((c + w) * μ.val 1 - c) := by
    intro t
    have h := MathlibExt.AffineRecurrence.errorCorrection_eq (c + w) 0
      (v := fun t ↦ (c + w) * p t - c) (fun t ↦ by simp only [hrec t]; ring) t
    rw [hp0] at h
    simpa [sub_sub] using h
  have hdiff : ∀ t, p (t + 1) - p t = c - (c + w) * p t := fun t ↦ by rw [hrec t]; ring
  refine ⟨hrec, hclosed, fun h0 h2 ↦ ?_, fun t ↦ ?_, fun h1 hlt t ↦ ?_, fun h1 hle t ↦ ?_⟩
  · -- The update with gain `c + w` and target `c / (c + w)`.
    refine MathlibExt.AffineRecurrence.errorCorrection_tendsto (c + w) (c / (c + w))
      (fun t ↦ ?_) h0 h2
    rw [hrec t]
    field_simp
    ring
  · constructor <;> intro h <;> linarith [hdiff t]
  · have hpos : 0 < (1 - c - w) ^ t := pow_pos (by linarith) t
    have := hclosed t
    have : (c + w) * p t - c < 0 := by
      rw [this]; exact mul_neg_of_pos_of_neg hpos (by linarith)
    linarith [hdiff t]
  · have hnn : 0 ≤ (1 - c - w) ^ t := pow_nonneg (by linarith) t
    have := hclosed t
    have : 0 ≤ (c + w) * p t - c := by
      rw [this]; exact mul_nonneg hnn (by linarith)
    linarith [hdiff t]

/-- **If each change of state of a two-state chain is made only with probability $d$ from the first
state and $a$ from the second, the limit probability of the second state is $dc/(dc + aw)$: larger
than $c/(c + w)$ exactly when $a < d$, one exactly when $a = 0$, and, for $d, a > 0$, larger than
with fresh draws, which reach the second state with probability $q$, exactly when
$qw < c(1 - q)$.** Let $c, w > 0$ with $c + w < 2$, and let $d, a \le 1$ with $d + a > 0$. Let $Q$
be a stochastic matrix on two states, a first and a second, whose probability of moving from the
first state to the second is $dc$ and from the second to the first is $aw$; so $d, a \ge 0$. Let
$\mu$ be a probability distribution on the two states, and write $p_t$ for the probability of the
second state after $t$ steps of the chain $Q$ started from $\mu$.

1. $p_t$ tends to $dc/(dc + aw)$ as $t \to \infty$.
2. $c/(c + w) < dc/(dc + aw)$ exactly when $a < d$.
3. $dc/(dc + aw) = 1$ exactly when $a = 0$.
4. Assume $d, a > 0$, let $q$ be a real number and let $R$ be a stochastic matrix on the two states
   whose probability of moving from the first state to the second is $dq$ and from the second to the
   first is $a(1 - q)$; so $0 \le q \le 1$. Then the probability of the second state after $t$ steps
   of the chain $R$ started from $\mu$ tends to $dq/(dq + a(1 - q))$, and
   $dq/(dq + a(1 - q)) < dc/(dc + aw)$ exactly when $qw < c(1 - q)$.

For revision with a checker, with the first state "wrong" and the second "right", let $c, w \le 1$
be the probabilities that a revision corrects a wrong answer and spoils a right one, and let the
checker flag a wrong answer with probability $d$ and a right one with probability $a$,
independently of the revision. When only flagged answers are revised the answer follows the chain
$Q$; when a flagged answer is instead replaced by a fresh one, right with probability $q$
independently, it follows the chain $R$.

Source: derived here. Background: J. Huang and others, *Large Language Models Cannot Self-Correct
Reasoning Yet*, ICLR 2024 (not read; unverified). -/
theorem tendsto_sum_mul_matPow_thinned (Q : StochasticMatrix 1) (μ : Distribution 1)
    {c w d a : ℝ} (hc : 0 < c) (hw : 0 < w) (hcw : c + w < 2) (hd : d ≤ 1) (ha : a ≤ 1)
    (hda : 0 < d + a) (hQc : Q.prob 0 1 = d * c) (hQw : Q.prob 1 0 = a * w) :
    Tendsto (fun t ↦ ∑ i, μ.val i * Q.matPow t i 1) atTop
        (𝓝 (d * c / (d * c + a * w))) ∧
    (c / (c + w) < d * c / (d * c + a * w) ↔ a < d) ∧
    (d * c / (d * c + a * w) = 1 ↔ a = 0) ∧
    ∀ (R : StochasticMatrix 1) (q : ℝ), 0 < d → 0 < a →
      R.prob 0 1 = d * q → R.prob 1 0 = a * (1 - q) →
      Tendsto (fun t ↦ ∑ i, μ.val i * R.matPow t i 1) atTop
          (𝓝 (d * q / (d * q + a * (1 - q)))) ∧
        (d * q / (d * q + a * (1 - q)) < d * c / (d * c + a * w) ↔ q * w < c * (1 - q)) := by
  -- `d, a ≥ 0` because the cross probabilities of `Q` are nonnegative.
  have hd0 : 0 ≤ d := (mul_nonneg_iff_of_pos_right hc).1 (hQc ▸ Q.nonneg 0 1)
  have ha0 : 0 ≤ a := (mul_nonneg_iff_of_pos_right hw).1 (hQw ▸ Q.nonneg 1 0)
  have hpos : 0 < d * c + a * w := by
    rcases (lt_or_eq_of_le hd0) with hd' | hd'
    · nlinarith [mul_pos hd' hc, mul_nonneg ha0 hw.le]
    · subst hd'
      nlinarith [mul_pos (by linarith : 0 < a) hw]
  have hlt2 : d * c + a * w < 2 := by nlinarith
  have hcw0 : 0 < c + w := by linarith
  -- `0 ≤ q ≤ 1` because the cross probabilities of `R` are nonnegative.
  have hfresh : ∀ (R : StochasticMatrix 1) (q : ℝ), 0 < d → 0 < a → R.prob 0 1 = d * q →
      R.prob 1 0 = a * (1 - q) →
        0 < d * q + a * (1 - q) ∧ d * q + a * (1 - q) < 2 := by
    intro R q hd' ha' hRc hRw
    have hq0 : 0 ≤ q := (mul_nonneg_iff_of_pos_left hd').1 (hRc ▸ R.nonneg 0 1)
    have hq1 : 0 ≤ 1 - q := (mul_nonneg_iff_of_pos_left ha').1 (hRw ▸ R.nonneg 1 0)
    refine ⟨?_, by nlinarith⟩
    rcases hq0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · linarith [mul_pos hd' h, mul_nonneg ha'.le hq1]
  refine ⟨(sum_mul_matPow_two_state Q μ hQc hQw fun _ ↦ rfl).2.2.1 hpos hlt2, ?_, ?_,
    fun R q hd' ha' hRc hRw ↦ ⟨?_, ?_⟩⟩
  · rw [div_lt_div_iff₀ hcw0 hpos]
    constructor <;> intro h <;> nlinarith [mul_pos hc hw]
  · rw [div_eq_one_iff_eq hpos.ne']
    constructor
    · intro h
      have : a * w = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hw.ne'
    · intro h; rw [h]; ring
  · obtain ⟨hqpos, hq2⟩ := hfresh R q hd' ha' hRc hRw
    exact (sum_mul_matPow_two_state R μ hRc hRw fun _ ↦ rfl).2.2.1 hqpos hq2
  · rw [div_lt_div_iff₀ (hfresh R q hd' ha' hRc hRw).1 hpos]
    constructor <;> intro h <;> nlinarith [mul_pos hd' ha', mul_pos (mul_pos hd' ha') hc]

end MathlibExt.Probability.TwoStateChain
