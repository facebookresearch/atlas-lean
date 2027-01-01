/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.AffineRecurrence
import MathlibExt.Algebra.AffineRecurrenceConvergence

/-!
# Linear reward–inaction learning

Move the probability of the chosen arm toward $1$ after each reward. Its one-step mean drift is the
replicator field $\eta (\mu_1 - \mu_2) p (1 - p)$; for $\eta \ge 0$ it points toward the better arm.
Does the learner find that arm?

**Setting.** Two arms pay $1$ or $0$, independently from round to round, with means $\mu_1 \ge
\mu_2$. The learner plays arm $1$ with probability $p$. After a rewarded play of arm $1$, $p$ moves
to $p + \eta(1 - p)$; after a rewarded play of arm $2$, to $(1 - \eta) p$; after a round without
reward, it does not change. For $\mu_1, \mu_2, \eta, p_0 \in [0, 1]$, means and probabilities are
finite sums over the sequences of outcomes. For other real parameters a mean denotes a weighted sum
with possibly signed weights.

* `weight`, `update`, `meanAfter`: the weights of the $4$ outcomes of a round, the update, and the
  mean of a function of $p_t$ after $t$ rounds.
* `mean_step`: for all real parameters, one step moves the mean of $p$ by the replicator field
  $\eta(\mu_1 - \mu_2) p(1 - p)$, the means telescope, and $p_0 \in \{0, 1\}$ never moves.
* `sum_meanAfter_le`: for $0 \le \mu_2 \le \mu_1 \le 1$, $0 \le \eta \le 1$ and $p_0 \in [0, 1]$,
  $\eta(\mu_1-\mu_2)\sum_{t<T}\mathbb E[p_t(1-p_t)]\le1-p_0$ for every $T$; when the second arm
  never pays, $\mathbb{E}[1 - p_T] \le (1 - p_0)/(\eta \mu_1 p_0 (T + 1))$ for
  $\mu_1, \eta, p_0 > 0$.
* `finds_better_arm`: for $0 < \mu_2 < \mu_1 \le 1$, $0 < \eta \le 1$, $p_0 \in [0, 1]$ and
  $0 < \delta < 1/2$, eventually, up to any $\varepsilon > 0$, $\mathbb{P}(p_t \ge 1 - \delta)$ is
  at least $(r^{\delta/\eta} - r^{p_0/\eta})/(r^{\delta/\eta} - r^{1/\eta})$, with
  $r = \mu_2/\mu_1$.
* `step_one`: for $\eta=1$ the first rewarded play decides for ever. If
  $0<p_0\mu_1+(1-p_0)\mu_2\le1$, the mean probability of arm $1$ tends to
  $p_0\mu_1/(p_0\mu_1+(1-p_0)\mu_2)$.

**Reading.** For $0\le\mu_2<\mu_1\le1$, $0\le\eta\le1$ and $p_0\in[0,1]$, the one-step mean drift at
$p$ is $\eta(\mu_1-\mu_2)p(1-p)$. If $\eta>0$, the means of $p_t(1-p_t)$ over any number of rounds
sum to at most $(1-p_0)/(\eta(\mu_1-\mu_2))$. With a unit step the first rewarded play decides for
ever: for $p_0 = 1/2$ and means $0.6$ and $0.4$, the mean probability of the better arm tends to
$0.6$, not to $1$.

## References

* K. S. Narendra and M. A. L. Thathachar, *Learning Automata: An Introduction*, Prentice Hall, 1989.
* T. Börgers and R. Sarin, *Learning through reinforcement and replicator dynamics*, Journal of
  Economic Theory 77 (1997).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.LinearRewardInaction

open Finset Filter Topology

/-- **Weights of the outcomes of one round.** For mean rewards $\mu_1, \mu_2$ of two arms and a
probability $p$ of playing arm $1$, the weights of the $4$ outcomes (arm, reward): $p \mu_1$ for arm
$1$ rewarded, $p (1 - \mu_1)$ for arm $1$ not rewarded, $(1 - p) \mu_2$ for arm $2$ rewarded and
$(1 - p)(1 - \mu_2)$ for arm $2$ not rewarded. For $p, \mu_1, \mu_2 \in [0, 1]$ these model a choice
of arm $1$ with probability $p$ and arm $2$ otherwise, followed by a binary reward with probability
$\mu_i$ conditional on choosing arm $i$; for other real numbers they are possibly signed weights of
sum $1$.

Source: introduced here as notation. -/
def weight (μ₁ μ₂ p : ℝ) : Bool × Bool → ℝ
  | (true, true) => p * μ₁
  | (true, false) => p * (1 - μ₁)
  | (false, true) => (1 - p) * μ₂
  | (false, false) => (1 - p) * (1 - μ₂)

/-- **The linear reward–inaction update.** For real $\eta$ and $p$, the new value is $p + \eta (1 -
p)$ after a rewarded play of arm $1$, $(1 - \eta) p$ after a rewarded play of arm $2$, and $p$
without a reward. For $\eta, p \in [0, 1]$, $p$ stands for the probability of playing arm $1$ and a
reward moves the chosen arm's probability a fraction $\eta$ of the way to $1$.

Source: the linear reward–inaction scheme of K. S. Narendra and M. A. L. Thathachar, *Learning
Automata: An Introduction*, Prentice Hall, 1989; written here for two arms. -/
def update (η p : ℝ) : Bool × Bool → ℝ
  | (true, true) => p + η * (1 - p)
  | (false, true) => (1 - η) * p
  | (_, false) => p

/-- **Weighted mean of a function of the state after $t$ rounds.** For real $\mu_1, \mu_2, \eta, p$,
a function $f$ and a number $t$ of rounds: for $t = 0$ the value $f(p)$; for $t + 1$ the sum over
the $4$ outcomes $o$ of the first round of their weight at $p$ times the weighted mean after $t$
rounds from the updated state. This represents a sum over the $4^t$ sequences of outcomes, with each
sequence weighted by the product of its state-dependent weights. For $\mu_1, \mu_2, \eta, p \in [0,
1]$ it stands for the expectation of $f(p_t)$ from $p_0 = p$, and for an indicator it gives the
probability of the corresponding event.

Source: introduced here as notation. -/
noncomputable def meanAfter (μ₁ μ₂ η : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, p => f p
  | t + 1, p => ∑ o, weight μ₁ μ₂ p o * meanAfter μ₁ μ₂ η f t (update η p o)

/-! ### Sums over outcomes, linearity and order -/

-- The weights sum to one.
private theorem sum_weight (μ₁ μ₂ p : ℝ) : ∑ o, weight μ₁ μ₂ p o = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight]
  ring

-- The mean after `t + 1` rounds is the mean after `t` rounds of the one-step mean.
private theorem meanAfter_succ' (μ₁ μ₂ η : ℝ) (f : ℝ → ℝ) :
    ∀ (t : ℕ) (p : ℝ), meanAfter μ₁ μ₂ η f (t + 1) p =
      meanAfter μ₁ μ₂ η (fun q => ∑ o, weight μ₁ μ₂ q o * f (update η q o)) t p
  | 0, p => rfl
  | t + 1, p => by
    rw [meanAfter, meanAfter]
    exact Finset.sum_congr rfl fun o _ => by rw [meanAfter_succ' μ₁ μ₂ η f t]

-- The mean is linear in the function.
private theorem meanAfter_linear (μ₁ μ₂ η : ℝ) (f g : ℝ → ℝ) (a b : ℝ) :
    ∀ (t : ℕ) (p : ℝ), meanAfter μ₁ μ₂ η (fun q => a * f q + b * g q) t p =
      a * meanAfter μ₁ μ₂ η f t p + b * meanAfter μ₁ μ₂ η g t p
  | 0, p => rfl
  | t + 1, p => by
    simp only [meanAfter, meanAfter_linear μ₁ μ₂ η f g a b t, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun o _ => by ring

-- The mean of a constant is the constant.
private theorem meanAfter_const (μ₁ μ₂ η c : ℝ) :
    ∀ (t : ℕ) (p : ℝ), meanAfter μ₁ μ₂ η (fun _ => c) t p = c
  | 0, p => rfl
  | t + 1, p => by
    simp only [meanAfter, meanAfter_const μ₁ μ₂ η c t, ← Finset.sum_mul, sum_weight, one_mul]

-- For probabilities, the weights are nonnegative and the updates stay in `[0, 1]`.
private theorem weight_nonneg {μ₁ μ₂ p : ℝ} (hμ₁0 : 0 ≤ μ₁) (hμ₁ : μ₁ ≤ 1) (hμ₂0 : 0 ≤ μ₂)
    (hμ₂ : μ₂ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (o : Bool × Bool) : 0 ≤ weight μ₁ μ₂ p o := by
  obtain ⟨_ | _, _ | _⟩ := o <;> simp only [weight] <;> nlinarith

private theorem update_mem {η p : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (o : Bool × Bool) : 0 ≤ update η p o ∧ update η p o ≤ 1 := by
  obtain ⟨_ | _, _ | _⟩ := o <;> simp only [update] <;> constructor <;> nlinarith

-- For probabilities, the mean is monotone in the function on `[0, 1]`.
private theorem meanAfter_mono {μ₁ μ₂ η : ℝ} (hμ₁0 : 0 ≤ μ₁) (hμ₁ : μ₁ ≤ 1) (hμ₂0 : 0 ≤ μ₂)
    (hμ₂ : μ₂ ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {f g : ℝ → ℝ}
    (hfg : ∀ q, 0 ≤ q → q ≤ 1 → f q ≤ g q) :
    ∀ (t : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 → meanAfter μ₁ μ₂ η f t p ≤ meanAfter μ₁ μ₂ η g t p
  | 0, p, hp0, hp1 => hfg p hp0 hp1
  | t + 1, p, hp0, hp1 => by
    simp only [meanAfter]
    refine Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_
      (weight_nonneg hμ₁0 hμ₁ hμ₂0 hμ₂ hp0 hp1 o)
    obtain ⟨h0, h1⟩ := update_mem hη0 hη1 hp0 hp1 o
    exact meanAfter_mono hμ₁0 hμ₁ hμ₂0 hμ₂ hη0 hη1 hfg t _ h0 h1

-- For `μ₁, η ∈ [0, 1]`, `μ₂ = 0` and `a ≥ 0`, the mean is monotone in the function on
-- `[a, 1]` from every start in `[a, 1]`.
private theorem meanAfter_mono_of_ge {μ₁ η a : ℝ} (hμ₁0 : 0 ≤ μ₁) (hμ₁ : μ₁ ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha : 0 ≤ a) {f g : ℝ → ℝ}
    (hfg : ∀ q, a ≤ q → q ≤ 1 → f q ≤ g q) :
    ∀ (t : ℕ) (p : ℝ), a ≤ p → p ≤ 1 → meanAfter μ₁ 0 η f t p ≤ meanAfter μ₁ 0 η g t p
  | 0, p, hp0, hp1 => hfg p hp0 hp1
  | t + 1, p, hp0, hp1 => by
    simp only [meanAfter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have ih := meanAfter_mono_of_ge hμ₁0 hμ₁ hη0 hη1 ha hfg t
    have h1 := ih (update η p (true, true)) (by simp only [update]; nlinarith)
      (by simp only [update]; nlinarith)
    have h2 := ih (update η p (true, false)) (by simp only [update]; linarith)
      (by simp only [update]; linarith)
    have h4 := ih (update η p (false, false)) (by simp only [update]; linarith)
      (by simp only [update]; linarith)
    have w1 : 0 ≤ weight μ₁ 0 p (true, true) := by simp only [weight]; nlinarith
    have w2 : 0 ≤ weight μ₁ 0 p (true, false) := by simp only [weight]; nlinarith
    have w4 : 0 ≤ weight μ₁ 0 p (false, false) := by simp only [weight]; nlinarith
    have w3 : weight μ₁ 0 p (false, true) = 0 := by simp only [weight]; ring
    rw [w3, zero_mul, zero_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 w1, mul_le_mul_of_nonneg_left h2 w2,
      mul_le_mul_of_nonneg_left h4 w4]

/-- **For every real $\mu_1, \mu_2, \eta, p_0$, one step of the linear reward–inaction rule moves
the mean of $p$ by the replicator field $\eta (\mu_1 - \mu_2) p (1 - p)$, so that
$\mathbb{E} p_T - p_0 = \eta (\mu_1 - \mu_2) \sum_{t < T} \mathbb{E}[p_t (1 - p_t)]$, and a start at
$0$ or $1$ never moves.** Let $\mu_1, \mu_2, \eta, p_0$ be real numbers and $T$ a number of rounds,
and write $\mathbb{E} f(p_t)$ for the mean of $f(p_t)$ over the sequences of outcomes from $p_0$,
with the weights $p\mu_1$, $p(1 - \mu_1)$, $(1 - p)\mu_2$, $(1 - p)(1 - \mu_2)$ of the $4$ outcomes.
Then:

1. the weights at every $p$ sum to $1$;
2. for every $p$, the mean of the updated probability minus $p$ is
   $\eta (\mu_1 - \mu_2) \, p (1 - p)$;
3. $\mathbb{E} p_T - p_0 = \eta (\mu_1 - \mu_2) \sum_{t < T} \mathbb{E}[p_t (1 - p_t)]$;
4. if $p_0 = 0$ or $p_0 = 1$, then $\mathbb{E} f(p_T) = f(p_0)$ for every function $f$.

For $p_0, \mu_1, \mu_2, \eta \in [0, 1]$ these are statements about means of the learner's
probability; for other real numbers they are polynomial identities.

Source: the identification of the conditional expected increment, scaled by $\eta$, with the
replicator field (item 2) is in T. Börgers and R. Sarin, *Learning through reinforcement and
replicator dynamics*, Journal of Economic Theory 77 (1997). The absorbing pure states of item 4 are
part of the linear reward–inaction scheme of K. S. Narendra and M. A. L. Thathachar, *Learning
Automata: An Introduction*, Prentice Hall, 1989. Derived here: item 3 in this form. -/
theorem mean_step (μ₁ μ₂ η p₀ : ℝ) (T : ℕ) :
    (∀ p, ∑ o, weight μ₁ μ₂ p o = 1) ∧
    (∀ p, ∑ o, weight μ₁ μ₂ p o * update η p o - p = η * (μ₁ - μ₂) * (p * (1 - p))) ∧
    meanAfter μ₁ μ₂ η id T p₀ - p₀ =
      η * (μ₁ - μ₂) * ∑ t ∈ range T, meanAfter μ₁ μ₂ η (fun p => p * (1 - p)) t p₀ ∧
    (p₀ = 0 ∨ p₀ = 1 → ∀ f, meanAfter μ₁ μ₂ η f T p₀ = f p₀) := by
  have hstep : ∀ p, ∑ o, weight μ₁ μ₂ p o * update η p o - p =
      η * (μ₁ - μ₂) * (p * (1 - p)) := by
    intro p
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, update]
    ring
  refine ⟨sum_weight μ₁ μ₂, hstep, ?_, ?_⟩
  · induction T with
    | zero => simp [meanAfter]
    | succ T ih =>
      rw [sum_range_succ, mul_add, ← ih, meanAfter_succ']
      simp only [id_eq]
      have h := meanAfter_linear μ₁ μ₂ η (fun q => ∑ o, weight μ₁ μ₂ q o * update η q o) id 1 (-1)
        T p₀
      have h' := meanAfter_linear μ₁ μ₂ η (fun q => q * (1 - q)) id (η * (μ₁ - μ₂)) 0 T p₀
      have e : (fun q => 1 * ∑ o, weight μ₁ μ₂ q o * update η q o + -1 * id q) =
          fun q => η * (μ₁ - μ₂) * (q * (1 - q)) + 0 * id q := by
        funext q
        have := hstep q
        simp only [id]
        linarith
      rw [e, h'] at h
      linarith
  · rintro (rfl | rfl) f
    · induction T with
      | zero => rfl
      | succ T ih =>
        rw [meanAfter]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, update]
        simp only [mul_zero, add_zero, sub_zero, zero_mul, ih]
        ring
    · induction T with
      | zero => rfl
      | succ T ih =>
        rw [meanAfter]
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, update]
        simp only [sub_self, mul_zero, add_zero, zero_mul, ih]
        ring

/-- **For mean rewards $0 \le \mu_2 \le \mu_1 \le 1$, a step $0 \le \eta \le 1$ and a start
$p_0 \in [0, 1]$, the linear reward–inaction learner has
$\eta (\mu_1 - \mu_2) \sum_{t < T} \mathbb{E}[p_t (1 - p_t)] \le 1 - p_0$ for every $T$, and when
the second arm never pays ($\mu_2 = 0$), with $\mu_1, \eta, p_0 > 0$, the mean probability of the
second arm after $T$ rounds is at most $(1 - p_0)/(\eta \mu_1 p_0 (T + 1))$.** Let
$0 \le \mu_2 \le \mu_1 \le 1$, $0 \le \eta \le 1$, $0 \le p_0 \le 1$ and $T$ a number of rounds, and
let $\mathbb{E} f(p_t)$ be the mean of $f(p_t)$ over the sequences of outcomes from $p_0$. Then:

1. $\eta (\mu_1 - \mu_2) \sum_{t < T} \mathbb{E}[p_t (1 - p_t)] \le 1 - p_0$;
2. if $\mu_2 = 0$, $p_0 > 0$, $\eta > 0$ and $\mu_1 > 0$, then
   $\mathbb{E}[1 - p_T] \le (1 - p_0)/(\eta \mu_1 p_0 (T + 1))$.

Source: the linear reward–inaction rule is described by K. S. Narendra and M. A. L. Thathachar,
*Learning Automata: An Introduction*, Prentice Hall, 1989. Derived here: the two quantitative bounds
in this form. -/
theorem sum_meanAfter_le {μ₁ μ₂ η p₀ : ℝ} (hμ₂ : 0 ≤ μ₂) (hμ : μ₂ ≤ μ₁) (hμ₁ : μ₁ ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (T : ℕ) :
    η * (μ₁ - μ₂) * ∑ t ∈ range T, meanAfter μ₁ μ₂ η (fun p => p * (1 - p)) t p₀ ≤ 1 - p₀ ∧
    (μ₂ = 0 → 0 < p₀ → 0 < η → 0 < μ₁ →
      meanAfter μ₁ μ₂ η (fun p => 1 - p) T p₀ ≤ (1 - p₀) / (η * μ₁ * p₀ * (T + 1))) := by
  have hμ₁0 : 0 ≤ μ₁ := hμ₂.trans hμ
  have hμ₂1 : μ₂ ≤ 1 := hμ.trans hμ₁
  -- the mean of `p_T` is at most one
  have hle1 : ∀ T, meanAfter μ₁ μ₂ η id T p₀ ≤ 1 := by
    intro T
    have := meanAfter_mono hμ₁0 hμ₁ hμ₂ hμ₂1 hη0 hη1 (f := id) (g := fun _ => 1)
      (fun q _ hq1 => hq1) T p₀ hp0 hp1
    rwa [meanAfter_const] at this
  have hsum : ∀ T, η * (μ₁ - μ₂) *
      ∑ t ∈ range T, meanAfter μ₁ μ₂ η (fun p => p * (1 - p)) t p₀ ≤ 1 - p₀ := by
    intro T
    have h := (mean_step μ₁ μ₂ η p₀ T).2.2.1
    linarith [hle1 T]
  refine ⟨hsum T, fun h0 hp hη hμ₁pos => ?_⟩
  subst h0
  set m : ℕ → ℝ := fun t => meanAfter μ₁ 0 η (fun p => p * (1 - p)) t p₀ with hm
  set a : ℕ → ℝ := fun t => meanAfter μ₁ 0 η (fun p => 1 - p) t p₀ with ha
  -- `a_t = 1 - E p_t`
  have haid : ∀ t, a t = 1 - meanAfter μ₁ 0 η id t p₀ := by
    intro t
    have h := meanAfter_linear μ₁ 0 η (fun _ => 1) id 1 (-1) t p₀
    rw [meanAfter_const] at h
    simp only [ha, id] at h ⊢
    have e : (fun q : ℝ => 1 * 1 + -1 * q) = fun q => 1 - q := by funext q; ring
    rw [e] at h
    linarith
  have hm0 : ∀ t, 0 ≤ m t := by
    intro t
    have := meanAfter_mono hμ₁0 hμ₁ le_rfl hμ₂1 hη0 hη1 (f := fun _ => 0)
      (g := fun p => p * (1 - p)) (fun q hq0 hq1 => mul_nonneg hq0 (by linarith)) t p₀ hp0 hp1
    rwa [meanAfter_const] at this
  -- `a` does not increase
  have hanti : ∀ t, a (t + 1) ≤ a t := by
    intro t
    have h1 := (mean_step μ₁ 0 η p₀ (t + 1)).2.2.1
    have h2 := (mean_step μ₁ 0 η p₀ t).2.2.1
    rw [sum_range_succ] at h1
    rw [haid, haid]
    have := hm0 t
    simp only [hm] at this
    have hprod := mul_nonneg (mul_nonneg hη0 hμ₁0) this
    rw [sub_zero] at h1 h2
    nlinarith
  -- `a_t ≤ m_t / p₀`
  have ham : ∀ t, a t ≤ m t / p₀ := by
    intro t
    have h := meanAfter_mono_of_ge hμ₁0 hμ₁ hη0 hη1 hp0 (f := fun q => 1 - q)
      (g := fun q => (1 / p₀) * (q * (1 - q)) + 0 * id q) (fun q hq0 hq1 => by
        rw [zero_mul, add_zero, div_mul_eq_mul_div, one_mul, le_div_iff₀ hp]
        nlinarith) t p₀ le_rfl hp1
    rw [meanAfter_linear] at h
    simp only [ha, hm]
    rw [div_eq_inv_mul, ← one_div]
    linarith
  have hT : ((T : ℝ) + 1) * a T ≤ ∑ t ∈ range (T + 1), a t := by
    have hge : ∀ t ∈ range (T + 1), a T ≤ a t := by
      intro t ht
      have htT : t ≤ T := Nat.lt_succ_iff.1 (mem_range.1 ht)
      exact (antitone_nat_of_succ_le hanti) htT
    have := Finset.card_nsmul_le_sum (range (T + 1)) a (a T) hge
    simpa [nsmul_eq_mul] using this
  have hsumm := hsum (T + 1)
  simp only [sub_zero] at hsumm
  have hsa : ∑ t ∈ range (T + 1), a t ≤ (∑ t ∈ range (T + 1), m t) / p₀ := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun t _ => ham t
  have hpos : 0 < η * μ₁ * p₀ * ((T : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hpos]
  have h3 : η * μ₁ * ∑ t ∈ range (T + 1), m t ≤ 1 - p₀ := hsumm
  have h4 : ((T : ℝ) + 1) * a T * p₀ ≤ ∑ t ∈ range (T + 1), m t := by
    have := mul_le_mul_of_nonneg_right (hT.trans hsa) hp.le
    rwa [div_mul_cancel₀ _ hp.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hη0 hμ₁0)]

/-- **For mean rewards $0 < \mu_2 < \mu_1 \le 1$, a step $0 < \eta \le 1$, a start $p_0 \in [0, 1]$
and $0 < \delta < 1/2$, with $r = \mu_2/\mu_1$, eventually, up to any $\varepsilon > 0$, the linear
reward–inaction learner plays the better arm with probability at least $1 - \delta$ with probability
at least $(r^{\delta/\eta} - r^{p_0/\eta})/(r^{\delta/\eta} - r^{1/\eta})$.** Let
$0 < \mu_2 < \mu_1 \le 1$, $0 < \eta \le 1$, $0 \le p_0 \le 1$, $0 < \delta < 1/2$ and
$r = \mu_2 / \mu_1$, and let $\mathbb{E}$ and $\mathbb{P}$ be the mean and the probability over the
sequences of outcomes from $p_0$. Write
$B = (r^{\delta/\eta} - r^{p_0/\eta})/(r^{\delta/\eta} - r^{1/\eta})$. Then:

1. for every $p \in [0, 1]$, the mean of $r^{p'/\eta}$ for the updated probability $p'$ is at most
   $r^{p/\eta}$;
2. for every $T$, $\sum_{t < T} \mathbb{P}(\delta \le p_t < 1 - \delta)$ is at most
   $(1 - p_0)/(\eta (\mu_1 - \mu_2) \delta (1 - \delta))$;
3. for every $t$, $\mathbb{P}(p_t \ge 1 - \delta) \ge B - \mathbb{P}(\delta \le p_t < 1 - \delta)$;
4. for every $\varepsilon > 0$, $\mathbb{P}(p_t \ge 1 - \delta) \ge B - \varepsilon$ for every large
   $t$.

Together: every finite partial sum of the probabilities that $p_t$ lies in the middle
$[\delta,1-\delta)$ has the stated bound, and for every $\varepsilon>0$, eventually the learner
plays the better arm with probability at least $1-\delta$ with probability at least $B-\varepsilon$.

Source: in substance, the small-step $\varepsilon$-optimality of linear reward–inaction for a fixed
positive initial probability of the better arm is in K. S. Narendra and M. A. L. Thathachar,
*Learning Automata: An Introduction*, Prentice Hall, 1989. Derived here: the choice of $r^{p/\eta}$,
its one-step inequality and the explicit bounds of items 2 to 4. -/
theorem finds_better_arm {μ₁ μ₂ η p₀ δ : ℝ} (hμ₂ : 0 < μ₂) (hμ : μ₂ < μ₁) (hμ₁ : μ₁ ≤ 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    (∀ p ∈ Set.Icc (0 : ℝ) 1,
      ∑ o, weight μ₁ μ₂ p o * (μ₂ / μ₁) ^ (update η p o / η) ≤ (μ₂ / μ₁) ^ (p / η)) ∧
    (∀ T : ℕ, ∑ t ∈ range T,
      meanAfter μ₁ μ₂ η (fun p => if δ ≤ p ∧ p < 1 - δ then 1 else 0) t p₀ ≤
        (1 - p₀) / (η * (μ₁ - μ₂) * (δ * (1 - δ)))) ∧
    (∀ t : ℕ, ((μ₂ / μ₁) ^ (δ / η) - (μ₂ / μ₁) ^ (p₀ / η)) /
        ((μ₂ / μ₁) ^ (δ / η) - (μ₂ / μ₁) ^ (1 / η)) -
        meanAfter μ₁ μ₂ η (fun p => if δ ≤ p ∧ p < 1 - δ then 1 else 0) t p₀ ≤
      meanAfter μ₁ μ₂ η (fun p => if 1 - δ ≤ p then 1 else 0) t p₀) ∧
    ∀ ε > 0, ∀ᶠ t in atTop,
      ((μ₂ / μ₁) ^ (δ / η) - (μ₂ / μ₁) ^ (p₀ / η)) /
          ((μ₂ / μ₁) ^ (δ / η) - (μ₂ / μ₁) ^ (1 / η)) - ε ≤
        meanAfter μ₁ μ₂ η (fun p => if 1 - δ ≤ p then 1 else 0) t p₀ := by
  have hμ₁0 : 0 < μ₁ := hμ₂.trans hμ
  have hμ₂1 : μ₂ ≤ 1 := hμ.le.trans hμ₁
  set r := μ₂ / μ₁ with hr
  have hr0 : 0 < r := div_pos hμ₂ hμ₁0
  have hr1 : r < 1 := (div_lt_one hμ₁0).2 hμ
  set L := Real.log r with hL
  have hrL : Real.exp L = r := Real.exp_log hr0
  have hrpow : ∀ x : ℝ, r ^ x = Real.exp (L * x) := fun x => by
    rw [Real.rpow_def_of_pos hr0]
  set mid : ℝ → ℝ := fun p => if δ ≤ p ∧ p < 1 - δ then 1 else 0 with hmid
  set top : ℝ → ℝ := fun p => if 1 - δ ≤ p then 1 else 0 with htop
  set ψ : ℝ → ℝ := fun q => r ^ (q / η) with hψ
  -- one step of `ψ`
  have hstep : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ∑ o, weight μ₁ μ₂ p o * r ^ (update η p o / η) ≤ r ^ (p / η) := by
    rintro p ⟨hp0', hp1'⟩
    set E := Real.exp (L * p / η) with hE
    set F := Real.exp (-L * p) with hF
    have e1 : r ^ ((p + η * (1 - p)) / η) = E * r * F := by
      rw [hrpow, ← hrL, hE, hF, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    have e2 : r ^ (p / η) = E := by rw [hrpow, hE]; congr 1; ring
    have e3 : r ^ ((1 - η) * p / η) = E * F := by
      rw [hrpow, hE, hF, ← Real.exp_add]
      congr 1
      field_simp
      ring
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, update]
    rw [e1, e2, e3]
    -- convexity of the exponential
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-L)) (sub_nonneg.2 hp1')
      hp0' (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have hexpL : Real.exp (-L) = μ₁ / μ₂ := by
      rw [Real.exp_neg, hrL, hr, inv_div]
    rw [hexpL] at hconv
    have hFle : μ₂ * F ≤ p * μ₁ + (1 - p) * μ₂ := by
      have := mul_le_mul_of_nonneg_left hconv hμ₂.le
      rw [hF, show -L * p = p * -L by ring]
      have e : μ₂ * (1 - p + p * (μ₁ / μ₂)) = p * μ₁ + (1 - p) * μ₂ := by
        field_simp
        ring
      linarith
    have hμr : μ₁ * r = μ₂ := by rw [hr]; field_simp
    have hE0 : 0 < E := Real.exp_pos _
    calc
      _ = E * (μ₂ * F + p * (1 - μ₁) + (1 - p) * (1 - μ₂)) := by
        rw [← hμr]
        ring
      _ ≤ E := by nlinarith
  -- The mean of `ψ` after any number of rounds is at most its initial value.
  have hsuper : ∀ t, meanAfter μ₁ μ₂ η ψ t p₀ ≤ ψ p₀ := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [meanAfter_succ']
      refine le_trans ?_ ih
      exact meanAfter_mono hμ₁0.le hμ₁ hμ₂.le hμ₂1 hη0.le hη1
        (fun q hq0 hq1 => hstep q ⟨hq0, hq1⟩) t p₀ hp0 hp1
  -- sums of the variance term
  have hsumv := fun T => (sum_meanAfter_le hμ₂.le hμ.le hμ₁ hη0.le hη1 hp0 hp1 T).1
  have hδ1 : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
  have hmidle : ∀ t, meanAfter μ₁ μ₂ η mid t p₀ ≤
      meanAfter μ₁ μ₂ η (fun p => p * (1 - p)) t p₀ / (δ * (1 - δ)) := by
    intro t
    have h := meanAfter_mono hμ₁0.le hμ₁ hμ₂.le hμ₂1 hη0.le hη1 (f := mid)
      (g := fun q => (1 / (δ * (1 - δ))) * (q * (1 - q)) + 0 * id q) (fun q hq0 hq1 => by
        simp only [hmid, zero_mul, add_zero]
        split_ifs with h
        · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hδ1, one_mul]
          nlinarith [h.1, h.2]
        · exact mul_nonneg (by positivity) (mul_nonneg hq0 (by linarith))) t p₀ hp0 hp1
    rw [meanAfter_linear] at h
    rw [div_eq_inv_mul, ← one_div]
    linarith
  have hmid0 : ∀ t, 0 ≤ meanAfter μ₁ μ₂ η mid t p₀ := by
    intro t
    have := meanAfter_mono hμ₁0.le hμ₁ hμ₂.le hμ₂1 hη0.le hη1 (f := fun _ => 0) (g := mid)
      (fun q _ _ => by simp only [hmid]; split_ifs <;> norm_num) t p₀ hp0 hp1
    rwa [meanAfter_const] at this
  have hgap : 0 < η * (μ₁ - μ₂) := mul_pos hη0 (by linarith)
  have hsummid : ∀ T : ℕ, ∑ t ∈ range T, meanAfter μ₁ μ₂ η mid t p₀ ≤
      (1 - p₀) / (η * (μ₁ - μ₂) * (δ * (1 - δ))) := by
    intro T
    calc ∑ t ∈ range T, meanAfter μ₁ μ₂ η mid t p₀
        ≤ ∑ t ∈ range T, meanAfter μ₁ μ₂ η (fun p => p * (1 - p)) t p₀ / (δ * (1 - δ)) :=
          Finset.sum_le_sum fun t _ => hmidle t
      _ = (∑ t ∈ range T, meanAfter μ₁ μ₂ η (fun p => p * (1 - p)) t p₀) / (δ * (1 - δ)) := by
          rw [Finset.sum_div]
      _ ≤ (1 - p₀) / (η * (μ₁ - μ₂) * (δ * (1 - δ))) := by
          rw [div_le_div_iff₀ hδ1 (mul_pos hgap hδ1)]
          have := hsumv T
          nlinarith
  -- the bound for every time
  have hD : 0 < ψ δ - ψ 1 := by
    simp only [hψ]
    exact sub_pos.2 (Real.rpow_lt_rpow_of_exponent_gt hr0 hr1
      (div_lt_div_of_pos_right (by linarith) hη0))
  have hψanti : ∀ x y : ℝ, x ≤ y → ψ y ≤ ψ x := fun x y hxy =>
    Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (div_le_div_of_nonneg_right hxy hη0.le)
  have hevery : ∀ t : ℕ, (ψ δ - ψ p₀) / (ψ δ - ψ 1) - meanAfter μ₁ μ₂ η mid t p₀ ≤
      meanAfter μ₁ μ₂ η top t p₀ := by
    intro t
    have hlow := meanAfter_mono hμ₁0.le hμ₁ hμ₂.le hμ₂1 hη0.le hη1
      (f := fun q => ψ δ * 1 + (-(ψ δ - ψ 1)) * (1 * mid q + 1 * top q)) (g := ψ)
      (fun q hq0 hq1 => by
        simp only [hmid, htop]
        by_cases h1 : q < δ
        · have h2 : ¬ (δ ≤ q ∧ q < 1 - δ) := fun h => absurd h.1 (not_le.2 h1)
          have h3 : ¬ (1 - δ ≤ q) := fun h => by linarith
          rw [ite_eq_right h2, ite_eq_right h3]
          have := hψanti q δ h1.le
          linarith
        · push Not at h1
          have := hψanti q 1 hq1
          by_cases h4 : q < 1 - δ
          · rw [ite_eq_left ⟨h1, h4⟩, ite_eq_right (by push Not; exact h4)]
            linarith
          · push Not at h4
            rw [ite_eq_right (fun h => absurd h.2 (not_lt.2 h4)), ite_eq_left h4]
            linarith) t p₀ hp0 hp1
    rw [meanAfter_linear, meanAfter_const, meanAfter_linear] at hlow
    have hs := hsuper t
    rw [sub_le_iff_le_add, div_le_iff₀ hD]
    nlinarith
  refine ⟨hstep, hsummid, hevery, fun ε hε => ?_⟩
  -- the probability of being in the middle at round `t` tends to zero
  have hsum : Summable fun t => meanAfter μ₁ μ₂ η mid t p₀ :=
    summable_of_sum_range_le hmid0 hsummid
  have hlim := hsum.tendsto_atTop_zero
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with t ht
  have := hevery t
  linarith

/-- **For the step $\eta = 1$ and every real $\mu_1, \mu_2, p_0$, the weighted mean of a function
after $t$ rounds combines its values at $1$, $0$ and $p_0$ with the weights $p_0 \mu_1 \sum_{s < t}
q^s$, $(1 - p_0) \mu_2 \sum_{s < t} q^s$ and $q^t$, where $q = 1 - p_0 \mu_1 - (1 - p_0) \mu_2$; for
probability parameters the first rewarded play decides for ever. If $0 < p_0 \mu_1 + (1 - p_0) \mu_2
\le 1$, the weighted mean of the state $p_t$ tends to $p_0 \mu_1/(p_0 \mu_1 + (1 - p_0) \mu_2)$; for
probability parameters this is the mean probability of playing arm $1$.** Let $\mu_1, \mu_2, p_0$ be
real numbers, $\eta = 1$, $q = 1 - p_0 \mu_1 - (1 - p_0) \mu_2$ the weight of a round without reward
at $p_0$, and $\mathbb{E} g(p_t)$ the weighted mean of $g(p_t)$ from $p_0$. The weights may be
signed. For $\mu_1, \mu_2, p_0 \in [0, 1]$ the formula describes fixation at the first reward, with
coincident values combined when $p_0$ is $0$ or $1$. Then:

1. for every function $g$ and every $t$, $\mathbb{E} g(p_t)$ equals
   $\big(p_0 \mu_1 \, g(1) + (1 - p_0) \mu_2 \, g(0)\big) \sum_{s < t} q^s + q^t g(p_0)$;
2. if $0 < p_0 \mu_1 + (1 - p_0) \mu_2 \le 1$, then
   $\mathbb{E} p_t \to p_0 \mu_1/(p_0 \mu_1 + (1 - p_0) \mu_2)$ as $t \to \infty$.

Source: the linear reward–inaction rule is described by K. S. Narendra and M. A. L. Thathachar,
*Learning Automata: An Introduction*, Prentice Hall, 1989. Derived here by setting $\eta = 1$:
absorption on the first rewarded play, the law of item 1 and the limit of item 2. -/
theorem step_one (μ₁ μ₂ p₀ : ℝ) (g : ℝ → ℝ) (t : ℕ) :
    meanAfter μ₁ μ₂ 1 g t p₀ =
      (p₀ * μ₁ * g 1 + (1 - p₀) * μ₂ * g 0) *
          ∑ s ∈ range t, (1 - p₀ * μ₁ - (1 - p₀) * μ₂) ^ s +
        (1 - p₀ * μ₁ - (1 - p₀) * μ₂) ^ t * g p₀ ∧
    (0 < p₀ * μ₁ + (1 - p₀) * μ₂ → p₀ * μ₁ + (1 - p₀) * μ₂ ≤ 1 →
      Tendsto (fun t => meanAfter μ₁ μ₂ 1 id t p₀) atTop
        (𝓝 (p₀ * μ₁ / (p₀ * μ₁ + (1 - p₀) * μ₂)))) := by
  set q := 1 - p₀ * μ₁ - (1 - p₀) * μ₂ with hq
  have hfix := fun (x : ℝ) (hx : x = 0 ∨ x = 1) (f : ℝ → ℝ) (T : ℕ) =>
    (mean_step μ₁ μ₂ 1 x T).2.2.2 hx f
  have hrec (f : ℝ → ℝ) : MathlibExt.AffineRecurrence.IsAffineRecurrence q
      (p₀ * μ₁ * f 1 + (1 - p₀) * μ₂ * f 0) (fun k => meanAfter μ₁ μ₂ 1 f k p₀) := by
    intro k
    change meanAfter μ₁ μ₂ 1 f (k + 1) p₀ =
      q * meanAfter μ₁ μ₂ 1 f k p₀ + (p₀ * μ₁ * f 1 + (1 - p₀) * μ₂ * f 0)
    rw [meanAfter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, weight, update]
    have h1 : p₀ + 1 * (1 - p₀) = 1 := by ring
    have h0 : (1 - 1) * p₀ = 0 := by ring
    rw [h1, h0, hfix 1 (Or.inr rfl), hfix 0 (Or.inl rfl), hq]
    ring
  constructor
  · exact ((hrec g).eq_pow_mul_add_geom_sum t).trans (add_comm _ _)
  · intro hs hs1
    have habs : |q| < 1 := by
      rw [hq]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hh : ∀ k : ℕ, meanAfter μ₁ μ₂ 1 id (k + 1) p₀ =
        q * meanAfter μ₁ μ₂ 1 id k p₀ + p₀ * μ₁ := by
      intro k
      simpa only [id_eq, mul_one, mul_zero, add_zero] using hrec id k
    have hlim := MathlibExt.AffineRecurrence.affine_tendsto_fixedPoint
      (x := fun k => meanAfter μ₁ μ₂ 1 id k p₀) hh habs
    have hden : 1 - q = p₀ * μ₁ + (1 - p₀) * μ₂ := by rw [hq]; ring
    rwa [hden] at hlim

end Cslib.MachineLearning.Bandit.LinearRewardInaction
