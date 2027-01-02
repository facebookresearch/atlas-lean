/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Cumulative reinforcement: does the learner learn the better action, and how fast?

A learner chooses between two actions with a probability proportional to the payoffs it has
accumulated with each of them. Does it learn the better action, and why do responders in the
ultimatum game learn so slowly to accept small offers?

* `expectedChoiceProb`: the expected probability $V_t$ of choosing $A$ after $t$ rounds, by the
  recursion over the first round.
* `expectedChoiceProb_one_sub_zero`: for $a, b \ge 0$ and $q_A, q_B > 0$,
  $V_1 - V_0 = p (1 - p) S (a - b) / ((S + a)(S + b))$ with $S = q_A + q_B$ and $p = q_A / S$.
* `expectedChoiceProb_mono`: for $a, b \ge 0$ and $q_A, q_B > 0$, $V_t \le V_{t+1}$ when
  $b \le a$, $V_t < V_{t+1}$ when $b < a$, and $V_t = V_0$ when $a = b$.
* `expectedChoiceProb_le`: for $0 \le b \le a$ and $q_A, q_B > 0$,
  $V_{t+1} - V_t \le (a - b) / (4 S)$ and $V_t \le V_0 + t (a - b) / (4 S)$ for every $t$.

**Reading.** For $a, b \ge 0$ and positive propensities, the learner learns the better action in
the sense that the expected probability of choosing it never decreases, and increases strictly
when it pays strictly more; when both actions pay the same, the expected probability stays at its
initial value: on average no learning, as in Pólya's urn. For $0 \le b \le a$ the learning is
slow when the payoffs are small against the initial propensities: the expected probability grows
by at most $(a - b) / (4 S)$ per round. A responder offered $\varepsilon > 0$ in the ultimatum game,
who earns $\varepsilon$ by accepting and $0$ by rejecting, raises its expected probability of
accepting by at most $\varepsilon / (4 S)$ per round.

Nothing is claimed for the limit of the probability of choosing $A$, for its law, or for more than
two actions.

## References

* A. E. Roth and I. Erev, *Learning in extensive-form games: experimental data and simple dynamic
  models in the intermediate term*, Games and Economic Behavior 8 (1995).
* E. Hopkins, *Two competing models of how people learn in games*, Econometrica 70 (2002).
* F. Eggenberger and G. Pólya, *Über die Statistik verketteter Vorgänge*, Zeitschrift für Angewandte
  Mathematik und Mechanik 3 (1923).
-/

@[expose] public section

namespace MathlibExt.GameTheory.CumulativeReinforcement

/-- **The expected probability that a cumulative-reinforcement learner chooses $A$ after $t$ rounds,
from the propensities $q_A$ and $q_B$, when $A$ pays $a$ and $B$ pays $b$.** The value is
$V_0(q_A, q_B) = q_A / (q_A + q_B)$ and, by the first round,
$V_{t+1}(q_A, q_B) = p V_t(q_A + a, q_B) + p' V_t(q_A, q_B + b)$ with the two weights
$p = q_A / (q_A + q_B)$ and $p' = q_B / (q_A + q_B)$, where $p' = 1 - p$ when $q_A + q_B \ne 0$.
For $a, b \ge 0$ and $q_A, q_B > 0$ it stands for the expected probability of choosing $A$ after $t$
rounds of the learner that chooses $A$ with probability $q_A / (q_A + q_B)$ and adds the payoff of
the chosen action to its propensity: the average, over the $2^t$ histories of choices weighted by
their probabilities, of the probability of $A$ at their end. For other values the formula is
computed with $x / 0 = 0$, so that both weights are $0$ when $q_A + q_B = 0$.

Source: in substance, the cumulative reinforcement rule of A. E. Roth and I. Erev, *Learning in
extensive-form games: experimental data and simple dynamic models in the intermediate term*, Games
and Economic Behavior 8 (1995). Written here for two actions with fixed payoffs, as an exact average
over the histories. -/
noncomputable def expectedChoiceProb (a b : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, qa, qb => qa / (qa + qb)
  | t + 1, qa, qb => qa / (qa + qb) * expectedChoiceProb a b t (qa + a) qb +
      qb / (qa + qb) * expectedChoiceProb a b t qa (qb + b)

variable {a b : ℝ}

/-! ### One round -/

-- The first round of the recursion.
private lemma expectedChoiceProb_succ_eq (t : ℕ) (qa qb : ℝ) :
    expectedChoiceProb a b (t + 1) qa qb = qa / (qa + qb) * expectedChoiceProb a b t (qa + a) qb +
      qb / (qa + qb) * expectedChoiceProb a b t qa (qb + b) := rfl

-- The change in one more round is the average of the changes after the first round.
private lemma change_succ_eq (t : ℕ) (qa qb : ℝ) :
    expectedChoiceProb a b (t + 2) qa qb - expectedChoiceProb a b (t + 1) qa qb =
      qa / (qa + qb) * (expectedChoiceProb a b (t + 1) (qa + a) qb -
        expectedChoiceProb a b t (qa + a) qb) +
      qb / (qa + qb) * (expectedChoiceProb a b (t + 1) qa (qb + b) -
        expectedChoiceProb a b t qa (qb + b)) := by
  rw [expectedChoiceProb_succ_eq (t + 1) qa qb, expectedChoiceProb_succ_eq t qa qb]
  ring

/-! ### Documented results -/

/-- **In one round, the expected probability that a cumulative-reinforcement learner chooses the
action $A$ changes by $p (1 - p) S (a - b) / ((S + a)(S + b))$, where $p = q_A / S$ and
$S = q_A + q_B$.** A learner chooses between two actions $A$ and $B$, which pay $a \ge 0$ and
$b \ge 0$. It keeps a propensity for each action, $q_A > 0$ and $q_B > 0$, chooses $A$ with
probability $q_A / (q_A + q_B)$, and adds the payoff of the chosen action to its propensity. Write
$S = q_A + q_B$ and $V_t$ for the expected probability of choosing $A$ after $t$ rounds. Then
$V_1 - V_0 = p (1 - p) S (a - b) / ((S + a)(S + b))$ with $p = q_A / S$. The factor
$S / ((S + a)(S + b))$ makes the change small when $S$ is large against the payoffs.

Source: in substance, the cumulative reinforcement rule of A. E. Roth and I. Erev, *Learning in
extensive-form games: experimental data and simple dynamic models in the intermediate term*, Games
and Economic Behavior 8 (1995). That the expected change is $p (1 - p) (a - b) / S$ to first order
in the payoffs, the replicator dynamic divided by the sum of the propensities, is, in substance, in
E. Hopkins, *Two competing models of how people learn in games*, Econometrica 70 (2002). Derived
here: the exact change in one round, with its proof. -/
theorem expectedChoiceProb_one_sub_zero (ha : 0 ≤ a) (hb : 0 ≤ b) {qa qb : ℝ} (hqa : 0 < qa)
    (hqb : 0 < qb) :
    expectedChoiceProb a b 1 qa qb - expectedChoiceProb a b 0 qa qb =
      qa / (qa + qb) * (qb / (qa + qb)) * (qa + qb) * (a - b) /
        ((qa + qb + a) * (qa + qb + b)) := by
  simp only [expectedChoiceProb]
  have h1 : qa + qb ≠ 0 := by linarith
  have h2 : qa + a + qb ≠ 0 := by linarith
  have h3 : qa + (qb + b) ≠ 0 := by linarith
  have h4 : qa + qb + a ≠ 0 := by linarith
  have h5 : qa + qb + b ≠ 0 := by linarith
  field_simp
  ring

-- The change in the first round has the sign of `a - b`; for `b ≤ a` it is at most
-- `(a - b) / (4 S)`.
private lemma drift_bounds (ha : 0 ≤ a) (hb : 0 ≤ b) {qa qb : ℝ} (hqa : 0 < qa) (hqb : 0 < qb) :
    (b ≤ a → 0 ≤ expectedChoiceProb a b 1 qa qb - expectedChoiceProb a b 0 qa qb) ∧
      (b < a → 0 < expectedChoiceProb a b 1 qa qb - expectedChoiceProb a b 0 qa qb) ∧
      (a = b → expectedChoiceProb a b 1 qa qb - expectedChoiceProb a b 0 qa qb = 0) ∧
      (b ≤ a → expectedChoiceProb a b 1 qa qb - expectedChoiceProb a b 0 qa qb ≤
        (a - b) / (4 * (qa + qb))) := by
  have hS : 0 < qa + qb := by linarith
  have hc : 0 < qa / (qa + qb) * (qb / (qa + qb)) * (qa + qb) /
      ((qa + qb + a) * (qa + qb + b)) := by positivity
  have hd' : expectedChoiceProb a b 1 qa qb - expectedChoiceProb a b 0 qa qb =
      qa / (qa + qb) * (qb / (qa + qb)) * (qa + qb) /
        ((qa + qb + a) * (qa + qb + b)) * (a - b) := by
    rw [expectedChoiceProb_one_sub_zero ha hb hqa hqb]; ring
  rw [hd']
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact mul_nonneg hc.le (by linarith)
  · exact mul_pos hc (by linarith)
  · rw [h, sub_self, mul_zero]
  · have e : qa / (qa + qb) * (qb / (qa + qb)) * (qa + qb) /
        ((qa + qb + a) * (qa + qb + b)) * (a - b) =
          qa * qb * (a - b) / ((qa + qb) * ((qa + qb + a) * (qa + qb + b))) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : qa * qb * 4 ≤ (qa + qb) ^ 2 := by nlinarith [sq_nonneg (qa - qb)]
    have hab : 0 ≤ a - b := by linarith
    have hprod : (qa + qb) ^ 2 ≤ (qa + qb + a) * (qa + qb + b) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hp (mul_nonneg hab hS.le)
    have h2 := mul_le_mul_of_nonneg_left hprod (mul_nonneg hab hS.le)
    nlinarith

/-- **The expected probability that a cumulative-reinforcement learner chooses the action that pays
more never decreases and increases strictly when that action pays strictly more; when both pay the
same it stays at its initial value, so that there is no learning on average.** A learner chooses
between two actions $A$ and $B$, which pay $a \ge 0$ and $b \ge 0$. It keeps a propensity for each
action, $q_A > 0$ and $q_B > 0$, chooses $A$ with probability $q_A / (q_A + q_B)$, and adds the
payoff of the chosen action to its propensity. Write $S = q_A + q_B$ and $V_t$ for the expected
probability of choosing $A$ after $t$ rounds. Then for every $t$: $V_t \le V_{t+1}$ if $b \le a$;
$V_t < V_{t+1}$ if $b < a$; and $V_t = q_A / (q_A + q_B)$ if $a = b$, so that with equal payoffs the
learner does not learn on average. The equality concerns the expectation only; no assertion is made
about individual paths.

Source: in substance, the cumulative reinforcement rule of A. E. Roth and I. Erev, *Learning in
extensive-form games: experimental data and simple dynamic models in the intermediate term*, Games
and Economic Behavior 8 (1995); the case $a = b$ with integer payoffs and propensities is the urn of
F. Eggenberger and G. Pólya, *Über die Statistik verketteter Vorgänge*, Zeitschrift für Angewandte
Mathematik und Mechanik 3 (1923). Derived here: the three statements for real payoffs and
propensities, with their proofs. -/
theorem expectedChoiceProb_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℕ) {qa qb : ℝ} (hqa : 0 < qa)
    (hqb : 0 < qb) :
    (b ≤ a → expectedChoiceProb a b t qa qb ≤ expectedChoiceProb a b (t + 1) qa qb) ∧
      (b < a → expectedChoiceProb a b t qa qb < expectedChoiceProb a b (t + 1) qa qb) ∧
      (a = b → expectedChoiceProb a b t qa qb = qa / (qa + qb)) := by
  -- the three properties of the change in one round, for every start
  have key : ∀ t : ℕ, ∀ qa qb : ℝ, 0 < qa → 0 < qb →
      (b ≤ a → 0 ≤ expectedChoiceProb a b (t + 1) qa qb - expectedChoiceProb a b t qa qb) ∧
      (b < a → 0 < expectedChoiceProb a b (t + 1) qa qb - expectedChoiceProb a b t qa qb) ∧
      (a = b → expectedChoiceProb a b (t + 1) qa qb - expectedChoiceProb a b t qa qb = 0) := by
    intro t
    induction t with
    | zero =>
      intro qa qb hqa hqb
      obtain ⟨h1, h2, h3, -⟩ := drift_bounds ha hb hqa hqb
      exact ⟨h1, h2, h3⟩
    | succ t ih =>
      intro qa qb hqa hqb
      rw [change_succ_eq t qa qb]
      obtain ⟨i1, i2, i3⟩ := ih (qa + a) qb (by linarith) hqb
      obtain ⟨j1, j2, j3⟩ := ih qa (qb + b) hqa (by linarith)
      have hp : 0 < qa / (qa + qb) := div_pos hqa (by linarith)
      have hq : 0 < qb / (qa + qb) := div_pos hqb (by linarith)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · exact add_nonneg (mul_nonneg hp.le (i1 h)) (mul_nonneg hq.le (j1 h))
      · exact add_pos (mul_pos hp (i2 h)) (mul_pos hq (j2 h))
      · rw [i3 h, j3 h]; ring
  obtain ⟨k1, k2, k3⟩ := key t qa qb hqa hqb
  refine ⟨fun h => by linarith [k1 h], fun h => by linarith [k2 h], fun h => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    have := (key t qa qb hqa hqb).2.2 h
    rw [← ih (key t qa qb hqa hqb).1 (key t qa qb hqa hqb).2.1 (key t qa qb hqa hqb).2.2]
    linarith

/-- **The expected probability that a cumulative-reinforcement learner chooses the action that pays
more grows by at most $(a - b) / (4 S)$ per round, where $S$ is the initial sum of the
propensities.** A learner chooses between two actions $A$ and $B$, which pay $a \ge 0$ and
$b \ge 0$. It keeps a propensity for each action, $q_A > 0$ and $q_B > 0$, chooses $A$ with
probability $q_A / (q_A + q_B)$, and adds the payoff of the chosen action to its propensity. Write
$S = q_A + q_B$ and $V_t$ for the expected probability of choosing $A$ after $t$ rounds. Let
$b \le a$. Then for every $t$: $V_{t+1} - V_t \le (a - b) / (4 S)$, and
$V_t \le q_A / S + t (a - b) / (4 S)$.

Source: in substance, the slow learning of this rule, as of responders who are offered little in the
ultimatum game, is in A. E. Roth and I. Erev, *Learning in extensive-form games: experimental data
and simple dynamic models in the intermediate term*, Games and Economic Behavior 8 (1995). Derived
here: the two bounds, with their proofs. -/
theorem expectedChoiceProb_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) (t : ℕ) {qa qb : ℝ}
    (hqa : 0 < qa) (hqb : 0 < qb) :
    expectedChoiceProb a b (t + 1) qa qb - expectedChoiceProb a b t qa qb ≤
        (a - b) / (4 * (qa + qb)) ∧
      expectedChoiceProb a b t qa qb ≤ qa / (qa + qb) + t * (a - b) / (4 * (qa + qb)) := by
  -- the change in one round is at most `(a - b) / (4 S)` for the initial sum `S`
  have key : ∀ t : ℕ, ∀ qa qb : ℝ, 0 < qa → 0 < qb →
      expectedChoiceProb a b (t + 1) qa qb - expectedChoiceProb a b t qa qb ≤
        (a - b) / (4 * (qa + qb)) := by
    intro t
    induction t with
    | zero =>
      intro qa qb hqa hqb
      exact (drift_bounds ha hb hqa hqb).2.2.2 hab
    | succ t ih =>
      intro qa qb hqa hqb
      have hS : 0 < qa + qb := by linarith
      rw [change_succ_eq t qa qb]
      have i1 := ih (qa + a) qb (by linarith) hqb
      have j1 := ih qa (qb + b) hqa (by linarith)
      have hab' : 0 ≤ a - b := by linarith
      have m1 : (a - b) / (4 * (qa + a + qb)) ≤ (a - b) / (4 * (qa + qb)) :=
        div_le_div_of_nonneg_left hab' (by positivity) (by linarith)
      have m2 : (a - b) / (4 * (qa + (qb + b))) ≤ (a - b) / (4 * (qa + qb)) :=
        div_le_div_of_nonneg_left hab' (by positivity) (by linarith)
      have hp : 0 ≤ qa / (qa + qb) := (div_pos hqa hS).le
      have hq : 0 ≤ qb / (qa + qb) := (div_pos hqb hS).le
      have hsum : qa / (qa + qb) + qb / (qa + qb) = 1 := by field_simp
      calc qa / (qa + qb) * (expectedChoiceProb a b (t + 1) (qa + a) qb -
            expectedChoiceProb a b t (qa + a) qb) +
          qb / (qa + qb) * (expectedChoiceProb a b (t + 1) qa (qb + b) -
            expectedChoiceProb a b t qa (qb + b))
          ≤ qa / (qa + qb) * ((a - b) / (4 * (qa + qb))) +
            qb / (qa + qb) * ((a - b) / (4 * (qa + qb))) :=
            add_le_add (mul_le_mul_of_nonneg_left (i1.trans m1) hp)
              (mul_le_mul_of_nonneg_left (j1.trans m2) hq)
        _ = (a - b) / (4 * (qa + qb)) := by rw [← add_mul, hsum, one_mul]
  refine ⟨key t qa qb hqa hqb, ?_⟩
  induction t with
  | zero => simp [expectedChoiceProb]
  | succ t ih =>
    have := key t qa qb hqa hqb
    push_cast
    rw [add_mul, add_div, one_mul]
    linarith

end MathlibExt.GameTheory.CumulativeReinforcement

end
