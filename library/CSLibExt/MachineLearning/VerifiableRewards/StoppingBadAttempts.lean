/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Stopping attempts that a monitor predicts to fail

A model tries a problem again and again until an attempt succeeds. In the middle of an attempt a
monitor says how promising it looks. When does stopping the attempts that look bad lower the mean
cost per solved problem, and which attempts should be stopped?

A complete attempt costs $1$. After the fraction $s$ of its cost, $0 \le s \le 1$, the monitor gives
a signal $z$ from a finite set, with probability $w(z)$; given $z$, the attempt succeeds with
probability $r(z)$ if it is finished. A rule is a set $K$ of signals: the attempts with a signal in
$K$ are finished, at cost $1$, the others are stopped, at cost $s$, whatever their result would have
been, and a stopped attempt never succeeds. One attempt costs
$c(K) = s + (1 - s)\sum_{z \in K} w(z)$ on average and succeeds with probability
$g(K) = \sum_{z \in K} w(z) r(z)$, and the cost per solution is $C(K) = c(K)/g(K)$ when $g(K) > 0$.
Some statements hold under weaker conditions on $s$, $w$ and $r$; outside the ranges of the model
they are about these numbers, not about probabilities or costs.

* `attemptCost`, `successProb`, `costPerSolution`: the numbers $c(K)$, $g(K)$ and $C(K)$, with
  $C(K) = 0$ by convention when $g(K) = 0$.
* `hasSum_cost_until_success`: for weights $w \ge 0$ of total $1$ and $r \le 1$, $c(K)$ and $g(K)$
  are the weighted sums, over all signals, of the cost and of the success probability under the rule
  $K$, and when $g(K) > 0$ the series $\sum_{n \ge 0} (1 - g(K))^n c(K)$ has the sum $C(K)$.
* `costPerSolution_alarm`: for a success probability $0 < p \le 1$ and a monitor that raises an
  alarm with probability $0 \le \alpha < 1$ on attempts that would succeed and $0 \le \beta \le 1$
  on those that would fail, stopping the attempts with an alarm has cost per solution
  $(s + (1 - s)(1 - f))/(p(1 - \alpha))$, with $f = \alpha p + \beta(1 - p)$, and this is less than
  the cost $1/p$ of finishing every attempt exactly when $\alpha < (1 - s) f$.
* `costPerSolution_alarm_ge`: for $0 < p < 1$, $0 < s < 1$, $0 \le \alpha < 1$ and $\beta \le 1$,
  the number $(s + (1 - s)(1 - f))/(p(1 - \alpha))$, which is that cost per solution when
  $\beta \ge 0$, is at least $(s + (1 - s)p)/p$, with equality exactly when $\alpha = 0$ and
  $\beta = 1$.
* `costPerSolution_le_iff`: for $0 \le s \le 1$, $w \ge 0$ and $r \ge 0$, if some rule has $g > 0$,
  a rule of least cost per solution among these rules exists, and a rule $K$ with $g(K) > 0$ is one
  exactly when every signal $z$ with $w(z) > 0$ and $r(z) C(K) > 1 - s$ is finished and every one
  with $r(z) C(K) < 1 - s$ is stopped.

**Reading.** When independent attempts are made with the same rule, the attempt $n + 1$ takes place
exactly when the first $n$ attempts failed, which has probability $(1 - g(K))^n$, so the series is
the mean total cost until the first success (not formalized); within one attempt the cost and the
success may depend on each other. For $0 \le s < 1$, a best rule $K$ finishes every attempt that
promises more successes per unit of cost still to come, $r(z)/(1 - s)$, than a new attempt under
this rule gives per unit of cost, $1/C(K)$, and stops every one that promises fewer. At $s = 1$
finishing costs nothing more, and a best rule finishes every signal with $w(z) > 0$ and $r(z) > 0$.
For the yes/no monitor with $f > 0$ and $s < 1$, stopping the attempts with an alarm pays exactly
when such an attempt succeeds with probability $\alpha p/f$ less than $(1 - s)p$. For $\alpha > 0$,
$0 < s < 1$ and $0 < p < 1$ this is $\beta/\alpha > 1 + s/((1 - s)(1 - p))$, a threshold that tends
to $1$ as $s$ decreases to $0$ and to $\infty$ as $s$ increases to $1$ (not formalized): when
$\beta > \alpha$, a monitor that acts early enough lowers the cost, while a late one needs a much
larger ratio. For $p = 1/10$, $s = 1/4$, $\alpha = 1/20$ and $\beta = 4/5$, the cost per solution
falls from $10$ to $365/76 \approx 4.80$; here $\beta/\alpha = 16$, above the threshold $37/27$. For
$0 < p < 1$ and $0 < s < 1$, stopping the attempts with an alarm cannot reduce the cost per solution
by a factor greater than $1/(s + (1 - s)p)$, and $s + (1 - s)p \ge \max(s, p)$. The solutions found
with a monitor need not have the law of all solutions: a monitor that raises alarms on long correct
answers removes them from the solutions found (not formalized). Nothing is claimed on monitors that
learn or on several looks at one attempt.

## References

* R. Cressman, V. Křivan, J. S. Brown and J. Garay, *Game-theoretic methods for functional response
  and optimal foraging behavior*, PLoS ONE 9 (2014), e88773, sections *Decision trees and the
  functional response for two prey types* and *Decision trees and extensive form games*, Eq. (4),
  for $p_A + p_B \le 1$ and $\pi_A / \tau_{Ah} > \pi_B / \tau_{Bh}$ (not read; unverified), for the
  case of two signals
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.VerifiableRewards.StoppingBadAttempts

variable {Z : Type*}

/-- **Mean cost of one attempt.** For a finite set of signals with weights $w(z)$, a number $s$ and
a set $K$ of signals,
$$c(K) = s + (1 - s) \sum_{z \in K} w(z).$$
When $w(z) \ge 0$ is the probability of the signal $z$, with total $1$, an attempt with a signal in
$K$ is finished at cost $1$ and the others are stopped at cost $s$, whatever their result would have
been, $c(K)$ is the mean cost of one attempt.

Source: introduced here. -/
def attemptCost (s : ℝ) (w : Z → ℝ) (K : Finset Z) : ℝ :=
  s + (1 - s) * ∑ z ∈ K, w z

/-- **Success probability of one attempt.** For a finite set of signals with weights $w(z)$, numbers
$r(z)$ and a set $K$ of signals,
$$g(K) = \sum_{z \in K} w(z)\, r(z).$$
When $w(z)$ is the probability of the signal $z$, $r(z)$ the probability that an attempt with the
signal $z$ succeeds if it is finished, the attempts with a signal in $K$ are finished and the others
are stopped and never succeed, $g(K)$ is the probability that one attempt succeeds.

Source: introduced here. -/
def successProb (w r : Z → ℝ) (K : Finset Z) : ℝ :=
  ∑ z ∈ K, w z * r z

/-- **Cost per solution.** For a finite set of signals with weights $w(z)$, numbers $r(z)$, a number
$s$ and a set $K$ of signals, the cost per solution is $C(K) = c(K)/g(K)$, where
$c(K) = s + (1 - s)\sum_{z \in K} w(z)$ and $g(K) = \sum_{z \in K} w(z) r(z)$; when $g(K) = 0$ the
quotient is $0$ by convention, which is not a cost.

Source: introduced here. -/
noncomputable def costPerSolution (s : ℝ) (w r : Z → ℝ) (K : Finset Z) : ℝ :=
  attemptCost s w K / successProb w r K

/-- **For signals with weights $w(z) \ge 0$ of total $1$, numbers $r(z) \le 1$ and a set $K$ of
signals, $c(K)$ and $g(K)$ are the weighted sums 1 and 2 below, and when $g(K) > 0$ the series
$\sum_{n \ge 0} (1 - g(K))^n\, c(K)$ has the sum $c(K)/g(K)$.** Let $Z$ be a finite set of signals
with $w(z) \ge 0$ and $\sum_z w(z) = 1$, let $r(z) \le 1$ for every $z$, let $s$ be a real number
and $K \subseteq Z$. Let $c(K) = s + (1 - s)\sum_{z \in K} w(z)$, $g(K) = \sum_{z \in K} w(z) r(z)$
and $C(K) = c(K)/g(K)$. Then:

1. $c(K) = \sum_z w(z)\, \kappa(z)$, where $\kappa(z) = 1$ for $z \in K$ and $\kappa(z) = s$
   otherwise;
2. $g(K) = \sum_z w(z)\, \rho(z)$, where $\rho(z) = r(z)$ for $z \in K$ and $\rho(z) = 0$ otherwise;
3. if $g(K) > 0$, then $\sum_{n \ge 0} (1 - g(K))^n\, c(K) = C(K)$.

When $0 \le s \le 1$ is the cost of a stopped attempt and $1$ that of a finished one, $w(z)$ is the
probability of the signal $z$ and $r(z) \in [0, 1]$ the probability that an attempt with this signal
succeeds if it is finished, $c(K)$ is the mean cost and $g(K)$ the success probability of one
attempt whose signals in $K$ are finished and whose other signals are stopped.

Source: derived here. -/
theorem hasSum_cost_until_success [Fintype Z] [DecidableEq Z] {s : ℝ} {w r : Z → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hw1 : ∑ z, w z = 1) (hr : ∀ z, r z ≤ 1) (K : Finset Z) :
    attemptCost s w K = ∑ z, w z * (if z ∈ K then 1 else s) ∧
      successProb w r K = ∑ z, w z * (if z ∈ K then r z else 0) ∧
      (0 < successProb w r K →
        HasSum (fun n : ℕ ↦ (1 - successProb w r K) ^ n * attemptCost s w K)
          (costPerSolution s w r K)) := by
  -- The cost of one attempt: `s` for every attempt, and `1 - s` more for those finished.
  have hc : attemptCost s w K = ∑ z, w z * (if z ∈ K then 1 else s) := by
    have : ∀ z, w z * (if z ∈ K then 1 else s) =
        s * w z + (if z ∈ K then (1 - s) * w z else 0) := fun z ↦ by
      split_ifs <;> ring
    simp only [this, sum_add_distrib, ← mul_sum, hw1, sum_ite_mem, univ_inter, attemptCost]
    ring
  have hg : successProb w r K = ∑ z, w z * (if z ∈ K then r z else 0) := by
    simp only [mul_ite, mul_zero, sum_ite_mem, univ_inter, successProb]
  refine ⟨hc, hg, fun hpos ↦ ?_⟩
  -- The success probability is at most `1`.
  have hle : successProb w r K ≤ 1 := by
    calc successProb w r K ≤ ∑ z ∈ K, w z :=
          sum_le_sum fun z _ ↦ by nlinarith [hw z, hr z]
      _ ≤ ∑ z, w z := sum_le_sum_of_subset_of_nonneg (subset_univ K) fun z _ _ ↦ hw z
      _ = 1 := hw1
  have h := (hasSum_geometric_of_lt_one (by linarith)
    (by linarith : 1 - successProb w r K < 1)).mul_right (attemptCost s w K)
  convert h using 1
  rw [costPerSolution, sub_sub_cancel, div_eq_inv_mul]

/-- **For a success probability $0 < p \le 1$ and a monitor that raises an alarm with probability
$0 \le \alpha < 1$ on attempts that would succeed and $0 \le \beta \le 1$ on those that would fail,
stopping the attempts with an alarm at the fraction $s$ has cost per solution
$(s + (1 - s)(1 - f))/(p(1 - \alpha))$, where $f = \alpha p + \beta (1 - p)$, and this is less than
the cost $1/p$ of finishing every attempt exactly when $\alpha < (1 - s) f$.** Let $0 < p \le 1$,
$0 \le \alpha < 1$, $0 \le \beta \le 1$ and $s$ be real numbers, and $f = \alpha p + \beta(1 - p)$,
the probability of an alarm. Consider the two signals "alarm", of probability $f$, with success
probability $\alpha p / f$ if the attempt is finished (read as $0$ when $f = 0$, a convention for an
impossible signal that changes nothing below), and "no alarm", of probability $1 - f$, with success
probability $(1 - \alpha) p / (1 - f)$. For a set $K$ of signals let $C(K) = c(K)/g(K)$, where
$c(K) = s + (1 - s)\sum_{z \in K} w(z)$ and $g(K) = \sum_{z \in K} w(z) r(z)$ for these
probabilities $w$ and success probabilities $r$. Then:

1. finishing every attempt gives $C = 1/p$;
2. finishing only the attempts without an alarm gives $C = (s + (1 - s)(1 - f))/(p(1 - \alpha))$;
3. this cost is less than $1/p$ exactly when $\alpha < (1 - s) f$;
4. if $f > 0$, then $\alpha < (1 - s) f$ exactly when $\alpha p / f < (1 - s) p$;
5. if $\alpha > 0$, $0 < s < 1$ and $p < 1$, then $\alpha < (1 - s) f$ exactly when
   $\beta / \alpha > 1 + s/((1 - s)(1 - p))$.

Source: derived here, except that, for $0 < s < 1$ and $0 < \alpha p/f < (1 - \alpha)p/(1 - f)$,
items 3 to 5, under their own conditions, are the comparison of the zero-one rule of optimal diet
choice for two prey types and algebraic forms of it, with the search time $s$, the encounter
probabilities $1 - f$ and $f$, the energies $(1 - \alpha)p/(1 - f)$ and $\alpha p/f$, and both
handling times equal to $1 - s$: R. Cressman, V. Křivan, J. S. Brown and J. Garay, *Game-theoretic
methods for functional response and optimal foraging behavior*, PLoS ONE 9 (2014), e88773, sections
*Decision trees and the functional response for two prey types* and *Decision trees and extensive
form games*, Eq. (4), for $p_A + p_B \le 1$ and $\pi_A / \tau_{Ah} > \pi_B / \tau_{Bh}$ (not read;
unverified). -/
theorem costPerSolution_alarm {p α β s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hα : 0 ≤ α) (hα1 : α < 1)
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    let f := α * p + β * (1 - p)
    let w : Bool → ℝ := fun z ↦ if z then f else 1 - f
    let r : Bool → ℝ := fun z ↦ if z then α * p / f else (1 - α) * p / (1 - f)
    costPerSolution s w r univ = 1 / p ∧
      costPerSolution s w r {false} = (s + (1 - s) * (1 - f)) / (p * (1 - α)) ∧
      (costPerSolution s w r {false} < 1 / p ↔ α < (1 - s) * f) ∧
      (0 < f → (α < (1 - s) * f ↔ r true < (1 - s) * p)) ∧
      (0 < α → 0 < s → s < 1 → p < 1 →
        (α < (1 - s) * f ↔ 1 + s / ((1 - s) * (1 - p)) < β / α)) := by
  intro f w r
  have hαp : 0 ≤ α * p := mul_nonneg hα hp.le
  have hβp : 0 ≤ β * (1 - p) := mul_nonneg hβ (by linarith)
  have hf0 : 0 ≤ f := by positivity
  -- The alarm rate is below `1`, since an attempt that would succeed raises no alarm with
  -- probability `1 - α > 0`.
  have hf1 : f < 1 := by
    have : β * (1 - p) ≤ 1 - p := by nlinarith
    have : 0 < (1 - α) * p := mul_pos (by linarith) hp
    simp only [f]; nlinarith
  have hf1' : (1 - f) ≠ 0 := by linarith
  have hwt : w true * r true = α * p := by
    simp only [w, r, ite_true]
    rcases eq_or_ne f 0 with h | h
    · have : α * p = 0 := by simp only [f] at h; linarith
      rw [h, this]; simp
    · field_simp
  have hwf : w false * r false = (1 - α) * p := by
    simp only [w, r, Bool.false_eq_true, ite_false]
    field_simp
  have hcf : costPerSolution s w r {false} = (s + (1 - s) * (1 - f)) / (p * (1 - α)) := by
    simp only [costPerSolution, attemptCost, successProb, sum_singleton, hwf]
    simp only [w, Bool.false_eq_true, ite_false]
    ring_nf
  have hpa : 0 < p * (1 - α) := mul_pos hp (by linarith)
  refine ⟨?_, hcf, ?_, fun hf ↦ ?_, fun hα0 hs0 hs1 hp1' ↦ ?_⟩
  · simp only [costPerSolution, attemptCost, successProb, Fintype.sum_bool, hwt, hwf]
    simp only [w, ite_true, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · rw [hcf, div_lt_div_iff₀ hpa hp]
    constructor <;> intro h <;> nlinarith
  · simp only [r, ite_true]
    rw [div_lt_iff₀ hf]
    constructor <;> intro h <;> nlinarith
  · have hD : 0 < (1 - s) * (1 - p) := mul_pos (by linarith) (by linarith)
    rw [show 1 + s / ((1 - s) * (1 - p)) = ((1 - s) * (1 - p) + s) / ((1 - s) * (1 - p)) by
      field_simp, div_lt_div_iff₀ hD hα0]
    simp only [f]
    constructor <;> intro h <;> nlinarith

/-- **For $0 < p < 1$, $0 < s < 1$, $0 \le \alpha < 1$ and $\beta \le 1$, the number
$(s + (1 - s)(1 - f))/(p(1 - \alpha))$, where $f = \alpha p + \beta(1 - p)$, is at least
$(s + (1 - s)p)/p$, with equality exactly when $\alpha = 0$ and $\beta = 1$, and
$s + (1 - s) p \ge \max(s, p)$.** Let $0 < p < 1$, $0 < s < 1$, $0 \le \alpha < 1$ and $\beta \le 1$
be real numbers, and $f = \alpha p + \beta(1 - p)$. Then:

1. $(s + (1 - s)(1 - f))/(p(1 - \alpha)) \ge (s + (1 - s)p)/p$;
2. equality holds exactly when $\alpha = 0$ and $\beta = 1$;
3. $\max(s, p) \le s + (1 - s)p$.

When also $\beta \ge 0$, the number on the left of item 1 is the cost per solution of stopping at
the fraction $s$ the attempts with an alarm, for attempts that succeed with probability $p$ and a
monitor that raises an alarm with probability $\alpha$ on attempts that would succeed and $\beta$ on
those that would fail.

Source: derived here. -/
theorem costPerSolution_alarm_ge {p α β s : ℝ} (hp : 0 < p) (hp1 : p < 1) (hα : 0 ≤ α)
    (hα1 : α < 1) (hβ1 : β ≤ 1) (hs : 0 < s) (hs1 : s < 1) :
    let f := α * p + β * (1 - p)
    (s + (1 - s) * p) / p ≤ (s + (1 - s) * (1 - f)) / (p * (1 - α)) ∧
      ((s + (1 - s) * (1 - f)) / (p * (1 - α)) = (s + (1 - s) * p) / p ↔ α = 0 ∧ β = 1) ∧
      max s p ≤ s + (1 - s) * p := by
  intro f
  have hpa : 0 < p * (1 - α) := mul_pos hp (by linarith)
  -- The gap between the two costs.
  have hgap : (s + (1 - s) * (1 - f)) / (p * (1 - α)) - (s + (1 - s) * p) / p =
      (α * s + (1 - s) * (1 - β) * (1 - p)) / (p * (1 - α)) := by
    have : (1 - α) ≠ 0 := by linarith
    field_simp
    simp only [f]
    ring
  have h1 : 0 ≤ α * s := mul_nonneg hα hs.le
  have h2 : 0 ≤ (1 - s) * (1 - β) * (1 - p) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  refine ⟨?_, ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩, max_le (by nlinarith) (by nlinarith)⟩
  · have : 0 ≤ (α * s + (1 - s) * (1 - β) * (1 - p)) / (p * (1 - α)) := by positivity
    linarith
  · have h0 : (α * s + (1 - s) * (1 - β) * (1 - p)) / (p * (1 - α)) = 0 := by
      rw [← hgap, h, sub_self]
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · have ha : α * s = 0 := by linarith
      have hb : (1 - s) * (1 - β) * (1 - p) = 0 := by linarith
      refine ⟨by simpa [hs.ne'] using ha, ?_⟩
      rcases mul_eq_zero.1 hb with hb | hb
      · rcases mul_eq_zero.1 hb with hb | hb
        · linarith
        · linarith
      · linarith
    · linarith
  · have : (α * s + (1 - s) * (1 - β) * (1 - p)) / (p * (1 - α)) = 0 := by
      rw [ha, hb]; ring
    linarith

-- The cost of a rule minus `C` times its success probability, as a sum over its signals.
private theorem attemptCost_sub_mul (s C : ℝ) (w r : Z → ℝ) (K : Finset Z) :
    attemptCost s w K - C * successProb w r K = s + ∑ z ∈ K, w z * ((1 - s) - C * r z) := by
  simp only [attemptCost, successProb, mul_sum]
  rw [add_sub_assoc, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun z _ ↦ by ring

-- The cost of an attempt is nonnegative.
private theorem attemptCost_nonneg {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {w : Z → ℝ}
    (hw : ∀ z, 0 ≤ w z) (K : Finset Z) : 0 ≤ attemptCost s w K :=
  add_nonneg hs (mul_nonneg (by linarith) (sum_nonneg fun z _ ↦ hw z))

-- The success probability is nonnegative.
private theorem successProb_nonneg {w r : Z → ℝ} (hw : ∀ z, 0 ≤ w z) (hr : ∀ z, 0 ≤ r z)
    (K : Finset Z) : 0 ≤ successProb w r K :=
  sum_nonneg fun z _ ↦ mul_nonneg (hw z) (hr z)

-- A rule `K'` with `attemptCost - C * successProb < 0` contradicts the optimality of a rule of
-- cost per solution `C`.
private theorem not_optimal {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {w r : Z → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hr : ∀ z, 0 ≤ r z) {C : ℝ} {K' : Finset Z}
    (hK' : attemptCost s w K' - C * successProb w r K' < 0)
    (hopt : ∀ K'' : Finset Z, 0 < successProb w r K'' → C ≤ costPerSolution s w r K'') :
    False := by
  rcases (successProb_nonneg hw hr K').lt_or_eq with hg | hg
  · have := hopt K' hg
    rw [costPerSolution, le_div_iff₀ hg] at this
    linarith
  · rw [← hg, mul_zero, sub_zero] at hK'
    linarith [attemptCost_nonneg hs hs1 hw K']

/-- **For $0 \le s \le 1$, weights $w(z) \ge 0$ and numbers $r(z) \ge 0$ on a finite set of signals,
if some rule has $g > 0$, then a rule of least cost per solution among the rules with $g > 0$
exists, and a rule $K$ with $g(K) > 0$ is one exactly when every signal $z$ with $w(z) > 0$ is
finished if $r(z) C(K) > 1 - s$ and stopped if $r(z) C(K) < 1 - s$.** Let $Z$ be a finite set of
signals with $w(z) \ge 0$ and $r(z) \ge 0$, and let $0 \le s \le 1$. For $K \subseteq Z$ let
$c(K) = s + (1 - s)\sum_{z \in K} w(z)$, $g(K) = \sum_{z \in K} w(z) r(z)$ and $C(K) = c(K)/g(K)$.
Let $K$ be a set with $g(K) > 0$. Then:

1. some $K_0$ with $g(K_0) > 0$ has $C(K_0) \le C(K')$ for every $K'$ with $g(K') > 0$;
2. $C(K) \le C(K')$ for every $K'$ with $g(K') > 0$ exactly when, for every $z$ with $w(z) > 0$,
   $z \in K$ implies $r(z) C(K) \ge 1 - s$ and $z \notin K$ implies $r(z) C(K) \le 1 - s$.

The rules compared are the sets of signals, each deciding from the signal of the attempt alone.
Adding to a best rule $K$, or removing from it, a signal with $r(z) C(K) = 1 - s$ gives another best
rule as long as $g$ stays positive, so several rules can have the least cost per solution.

Source: derived here, except that, for two signals $z_1, z_2$ with $w(z_1), w(z_2) > 0$,
$w(z_1) + w(z_2) \le 1$, $0 < s < 1$ and $0 < r(z_2) < r(z_1)$, items 1 and 2 follow from the
zero-one rule of optimal diet choice for two prey types, with the search time $s$, the encounter
probabilities $w(z_i)$, the energies $r(z_i)$ and both handling times equal to $1 - s$: R. Cressman,
V. Křivan, J. S. Brown and J. Garay, *Game-theoretic methods for functional response and optimal
foraging behavior*, PLoS ONE 9 (2014), e88773, sections *Decision trees and the functional response
for two prey types* and *Decision trees and extensive form games*, Eq. (4), for $p_A + p_B \le 1$
and $\pi_A / \tau_{Ah} > \pi_B / \tau_{Bh}$ (not read; unverified). -/
theorem costPerSolution_le_iff [Finite Z] {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {w r : Z → ℝ}
    (hw : ∀ z, 0 ≤ w z) (hr : ∀ z, 0 ≤ r z) {K : Finset Z} (hg : 0 < successProb w r K) :
    (∃ K₀ : Finset Z, 0 < successProb w r K₀ ∧ ∀ K' : Finset Z, 0 < successProb w r K' →
      costPerSolution s w r K₀ ≤ costPerSolution s w r K') ∧
    ((∀ K' : Finset Z, 0 < successProb w r K' →
        costPerSolution s w r K ≤ costPerSolution s w r K') ↔
      ∀ z, 0 < w z → (z ∈ K → 1 - s ≤ r z * costPerSolution s w r K) ∧
        (z ∉ K → r z * costPerSolution s w r K ≤ 1 - s)) := by
  classical
  have := Fintype.ofFinite Z
  set C := costPerSolution s w r K with hC
  -- At the rule itself, the cost equals `C` times the success probability.
  have hK : attemptCost s w K - C * successProb w r K = 0 := by
    rw [hC, costPerSolution, div_mul_cancel₀ _ hg.ne', sub_self]
  have hsum := attemptCost_sub_mul s C w r
  refine ⟨?_, ⟨fun hopt z hz ↦ ⟨fun hzK ↦ ?_, fun hzK ↦ ?_⟩, fun hcond K' hK' ↦ ?_⟩⟩
  · -- A rule of least cost per solution among the finitely many rules with a success.
    obtain ⟨K₀, hK₀, hmin⟩ := Finset.exists_min_image
      (univ.filter fun K' : Finset Z ↦ 0 < successProb w r K') (costPerSolution s w r)
      ⟨K, by simp [hg]⟩
    exact ⟨K₀, (mem_filter.1 hK₀).2, fun K' hK' ↦ hmin K' (by simp [hK'])⟩
  · -- Stopping the signal `z` would lower the cost per solution.
    by_contra hlt
    push Not at hlt
    refine not_optimal hs hs1 hw hr (K' := K.erase z) ?_ hopt
    have h1 := hsum K
    rw [← add_sum_erase K _ hzK] at h1
    rw [hsum (K.erase z)]
    have : 0 < w z * ((1 - s) - C * r z) := mul_pos hz (by linarith [mul_comm (r z) C])
    linarith
  · -- Finishing the signal `z` would lower the cost per solution.
    by_contra hlt
    push Not at hlt
    refine not_optimal hs hs1 hw hr (K' := insert z K) ?_ hopt
    rw [hsum (insert z K), sum_insert hzK]
    have h1 := hsum K
    have : w z * ((1 - s) - C * r z) < 0 :=
      mul_neg_of_pos_of_neg hz (by linarith [mul_comm (r z) C])
    linarith
  · -- Every signal finished has a nonpositive term, every signal stopped a nonnegative one.
    have hterm : ∀ z, (z ∈ K → w z * ((1 - s) - C * r z) ≤ 0) ∧
        (z ∉ K → 0 ≤ w z * ((1 - s) - C * r z)) := fun z ↦ by
      rcases (hw z).lt_or_eq with hz | hz
      · obtain ⟨h1, h2⟩ := hcond z hz
        exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hz.le (by linarith [h1 h, mul_comm (r z) C]),
          fun h ↦ mul_nonneg hz.le (by linarith [h2 h, mul_comm (r z) C])⟩
      · simp [← hz]
    have hle : ∑ z ∈ K, w z * ((1 - s) - C * r z) ≤ ∑ z ∈ K', w z * ((1 - s) - C * r z) := by
      rw [← sum_inter_add_sum_sdiff K K', ← sum_inter_add_sum_sdiff K' K, inter_comm]
      have ha : ∑ z ∈ K \ K', w z * ((1 - s) - C * r z) ≤ 0 :=
        sum_nonpos fun z hz ↦ (hterm z).1 (mem_sdiff.1 hz).1
      have hb : 0 ≤ ∑ z ∈ K' \ K, w z * ((1 - s) - C * r z) :=
        sum_nonneg fun z hz ↦ (hterm z).2 (mem_sdiff.1 hz).2
      linarith
    have h1 := hsum K
    have h2 := hsum K'
    rw [costPerSolution, le_div_iff₀ hK']
    linarith

end Cslib.MachineLearning.VerifiableRewards.StoppingBadAttempts
