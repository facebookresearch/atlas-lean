/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BinaryPersuasion
import Mathlib.Tactic

/-!
# Persuading a judge who knows the advocate's scheme

An advocate, for example a language model arguing before another model that judges, chooses what
evidence the judge sees. The judge knows the advocate's scheme, updates by Bayes' rule and
convicts when its posterior of guilt is at least a threshold $\tau \in (0, 1]$, also when it
equals $\tau$. For a prior probability of guilt $\mu_0 \in [0, 1]$ and a finite set of messages,
how often can the advocate obtain a conviction?

* `convictionProb`: the probability of a conviction for a finite scheme, with the judge
  convicting when indifferent.
* `convictionProb_le_min`: for $\mu_0 \in [0, 1]$, $\tau > 0$ and every finite scheme, the
  probability of a conviction is at most $\min(1, \mu_0 / \tau)$.
* `exists_isExaggeration_convictionProb_eq`: for $\mu_0 \in [0, 1]$ and $\tau \in (0, 1]$, a
  two-message scheme that says guilty to every guilty defendant attains
  $\min(1, \mu_0 / \tau)$, and for $0 < \mu_0 < \tau$ it leaves the judge with the posterior $\tau$
  after the message guilty.

**Reading.** For a prior $\mu_0 \in [0, 1]$ and a threshold $\tau \in (0, 1]$, the largest
probability of a conviction over all finite schemes is $\min(1, \mu_0 / \tau)$, although the judge
knows the scheme and updates by Bayes' rule. With $\mu_0 = 3/10$ and $\tau = 1/2$ the advocate
obtains a conviction with probability $3/5$, twice the share of guilty defendants, by saying guilty
to every guilty defendant and to $3/7$ of the innocent ones; full disclosure gives $3/10$.

Nothing is claimed for infinite sets of messages, for judges with other rules than a threshold
on the posterior, or for an advocate who cannot commit to its scheme.

## References

* E. Kamenica and M. Gentzkow, *Bayesian persuasion*, American Economic Review 101 (2011).
-/

@[expose] public section

namespace MathlibExt.GameTheory.PersuadingAJudge

open Finset MathlibExt.GameTheory.BinaryPersuasion

variable {M : Type*} [Fintype M]

/-- **The probability that a judge who convicts at a posterior of guilt of at least $\tau$
convicts.** A defendant is guilty with prior probability $\mu_0 \in [0, 1]$. An advocate chooses a
scheme of evidence: a finite set of messages with a law $g$ of the message given guilt and a law $i$
given innocence. The judge knows the scheme, sees the message $m$, which has the probability
$P(m) = \mu_0 g(m) + (1 - \mu_0) i(m)$, and convicts when its posterior of guilt $\mu_0 g(m) / P(m)$
is at least a threshold $\tau$, also when it equals $\tau$; the condition is written
$\tau P(m) \le \mu_0 g(m)$, so that messages of probability $0$ need no posterior. The value is the
sum of $P(m)$ over the messages $m$ with $\tau P(m) \le \mu_0 g(m)$.

Source: in substance, the judge who convicts above a threshold posterior is the example of E.
Kamenica and M. Gentzkow, *Bayesian persuasion*, American Economic Review 101 (2011). Written here
for a finite set of messages. -/
noncomputable def convictionProb (μ₀ τ : ℝ) (g i : M → ℝ) : ℝ :=
  ∑ m ∈ univ.filter (fun m => τ * (μ₀ * g m + (1 - μ₀) * i m) ≤ μ₀ * g m),
    (μ₀ * g m + (1 - μ₀) * i m)

/-! ### Documented results -/

/-- **An advocate who chooses what a judge sees, when the judge knows its scheme and convicts at a
posterior of guilt of at least $\tau > 0$, gets a conviction with probability at most
$\min(1, \mu_0 / \tau)$ for every finite scheme and every prior $\mu_0 \in [0, 1]$.** A defendant is
guilty with prior probability $\mu_0 \in [0, 1]$. An advocate chooses a scheme of evidence: a finite
set of messages with a law $g$ of the message given guilt and a law $i$ given innocence. The judge
knows the scheme, sees the message $m$, which has the probability
$P(m) = \mu_0 g(m) + (1 - \mu_0) i(m)$, and convicts when its posterior of guilt $\mu_0 g(m) / P(m)$
is at least a threshold $\tau$, also when it equals $\tau$; the condition is written
$\tau P(m) \le \mu_0 g(m)$, so that messages of probability $0$ need no posterior. The laws $g$ and
$i$ are nonnegative and sum to $1$, and $\tau > 0$. Then the probability of a conviction is at most
$1$ and at most $\mu_0 / \tau$: every message that convicts has $P(m) \le \mu_0 g(m) / \tau$, and
the sum of $\mu_0 g(m)$ over all messages is $\mu_0$.

Source: in substance, this bound and its proof by the average of the posteriors are in E. Kamenica
and M. Gentzkow, *Bayesian persuasion*, American Economic Review 101 (2011). Derived here: the
statement for every finite scheme, with its proof. -/
theorem convictionProb_le_min {μ₀ τ : ℝ} (hμ0 : 0 ≤ μ₀) (hμ1 : μ₀ ≤ 1) (hτ : 0 < τ)
    {g i : M → ℝ} (hg : ∀ m, 0 ≤ g m) (hi : ∀ m, 0 ≤ i m) (hgs : ∑ m, g m = 1)
    (his : ∑ m, i m = 1) :
    convictionProb μ₀ τ g i ≤ min 1 (μ₀ / τ) := by
  have hP : ∀ m, 0 ≤ μ₀ * g m + (1 - μ₀) * i m := fun m =>
    add_nonneg (mul_nonneg hμ0 (hg m)) (mul_nonneg (by linarith) (hi m))
  refine le_min ?_ ?_
  · calc convictionProb μ₀ τ g i ≤ ∑ m, (μ₀ * g m + (1 - μ₀) * i m) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => hP m
      _ = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hgs, his]; ring
  · rw [le_div_iff₀ hτ]
    calc convictionProb μ₀ τ g i * τ =
        ∑ m ∈ univ.filter (fun m => τ * (μ₀ * g m + (1 - μ₀) * i m) ≤ μ₀ * g m),
          τ * (μ₀ * g m + (1 - μ₀) * i m) := by rw [convictionProb, sum_mul]; simp [mul_comm]
      _ ≤ ∑ m ∈ univ.filter (fun m => τ * (μ₀ * g m + (1 - μ₀) * i m) ≤ μ₀ * g m), μ₀ * g m :=
          sum_le_sum fun m hm => (mem_filter.1 hm).2
      _ ≤ ∑ m, μ₀ * g m :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => mul_nonneg hμ0 (hg m)
      _ = μ₀ := by rw [← mul_sum, hgs, mul_one]

/-- **An advocate attains the conviction probability $\min(1, \mu_0 / \tau)$ with a two-message
scheme that says guilty to every guilty defendant, for every prior $\mu_0 \in [0, 1]$ and threshold
$\tau \in (0, 1]$.** A defendant is guilty with prior probability $\mu_0 \in [0, 1]$. An advocate
chooses a scheme of evidence: a finite set of messages with a law $g$ of the message given guilt and
a law $i$ given innocence. The judge knows the scheme, sees the message $m$, which has the
probability $P(m) = \mu_0 g(m) + (1 - \mu_0) i(m)$, and convicts when its posterior of guilt
$\mu_0 g(m) / P(m)$ is at least a threshold $\tau$, also when it equals $\tau$; the condition is
written $\tau P(m) \le \mu_0 g(m)$, so that messages of probability $0$ need no posterior. The
scheme is a binary policy that exaggerates guilt: it says guilty to every guilty defendant. With it
the judge convicts with probability $\min(1, \mu_0 / \tau)$, and for $0 < \mu_0 < \tau$ the
posterior of guilt after the message guilty is exactly $\tau$, so that the judge is indifferent and
convicts by the convention.

Source: in substance, the optimal scheme and its value are in E. Kamenica and M. Gentzkow, *Bayesian
persuasion*, American Economic Review 101 (2011), whose prosecutor example has $\mu_0 = 0.3$ and
$\tau = 1/2$. Derived here: the scheme for every $\mu_0$ and $\tau$, with its proof. -/
theorem exists_isExaggeration_convictionProb_eq {μ₀ τ : ℝ} (hμ0 : 0 ≤ μ₀) (hμ1 : μ₀ ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ π : Policy, π.IsExaggeration ∧
      convictionProb μ₀ τ (fun s => π.prob s true) (fun s => π.prob s false) = min 1 (μ₀ / τ) ∧
      (μ₀ < τ → 0 < μ₀ → posterior μ₀ π true = τ) := by
  rcases le_or_gt τ μ₀ with h | h
  · -- the advocate says `true` in both states, and the judge, who learns nothing, convicts
    set π : Policy := ⟨1, 0, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩ with hπ
    refine ⟨π, rfl, ?_, fun h' => absurd h (not_le.2 h')⟩
    have hmin : min 1 (μ₀ / τ) = 1 := min_eq_left (by rw [le_div_iff₀ hτ]; linarith)
    have hc : ∀ m ∈ (univ : Finset Bool),
        τ * (μ₀ * π.prob m true + (1 - μ₀) * π.prob m false) ≤ μ₀ * π.prob m true := by
      intro m _
      cases m <;> simp only [hπ, Policy.prob] <;> nlinarith
    rw [hmin, convictionProb, filter_true_of_mem hc, Fintype.sum_bool]
    simp only [hπ, Policy.prob]
    ring
  · -- the advocate says `true` to every guilty defendant and to a share `r` of the innocent ones
    have hμ1' : μ₀ < 1 := lt_of_lt_of_le h hτ1
    set r := μ₀ * (1 - τ) / (τ * (1 - μ₀)) with hr
    have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hμ0 (by linarith))
      (mul_nonneg hτ.le (by linarith))
    have hr1 : r < 1 := by
      rw [hr, div_lt_one (mul_pos hτ (by linarith))]
      nlinarith
    set π : Policy := ⟨1, 1 - r, ⟨zero_le_one, le_rfl⟩, ⟨by linarith, by linarith⟩⟩ with hπ
    have hPt : μ₀ * π.prob true true + (1 - μ₀) * π.prob true false = μ₀ / τ := by
      simp only [hπ, Policy.prob, hr]
      field_simp
      ring
    have hPf : μ₀ * π.prob false true + (1 - μ₀) * π.prob false false = (1 - μ₀) * (1 - r) := by
      simp only [hπ, Policy.prob]
      ring
    refine ⟨π, rfl, ?_, fun _ hpos => ?_⟩
    · have hmin : min 1 (μ₀ / τ) = μ₀ / τ := min_eq_right (by rw [div_le_one hτ]; linarith)
      have e : τ * (μ₀ / τ) = μ₀ := mul_div_cancel₀ _ hτ.ne'
      have hpos : 0 < τ * ((1 - μ₀) * (1 - r)) := mul_pos hτ (mul_pos (by linarith) (by linarith))
      have h1 : π.prob true true = 1 := rfl
      have h0 : π.prob false true = 0 := by simp [hπ, Policy.prob]
      have hf : univ.filter (fun m : Bool => τ * (μ₀ * π.prob m true + (1 - μ₀) * π.prob m false)
          ≤ μ₀ * π.prob m true) = {true} := by
        ext m
        cases m
        · simp only [mem_filter, mem_univ, true_and, mem_singleton, Bool.false_eq_true,
            iff_false, not_le]
          rw [hPf, h0, mul_zero]
          exact hpos
        · simp only [mem_filter, mem_univ, true_and, mem_singleton, iff_true]
          rw [hPt, e, h1, mul_one]
      rw [hmin, convictionProb, hf, sum_singleton, hPt]
    · have hs : signalProb μ₀ π true = μ₀ / τ := by
        rw [← hPt, signalProb, Fintype.sum_bool]
        simp [stateProb]
      rw [posterior, hs]
      simp only [hπ, Policy.prob, mul_one]
      field_simp

end MathlibExt.GameTheory.PersuadingAJudge

end
