/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inverse gap weighting pays its regret at one round with the squared error of the estimates

A learner who has estimates $f(a)$ of the mean rewards of $K$ actions must choose a law $p$ on the
actions. Inverse gap weighting gives each action $a$ other than a best estimated action the weight
$1/(K + \gamma (f(\mathrm{best}) - f(a)))$, for a parameter $\gamma > 0$, and the rest to the best
estimated action. Whatever the true mean rewards $g$, its expected regret against any action $a^*$
is paid by the squared error of the estimates:

$$
\sum_a p(a) (g(a^*) - g(a))
  \le \frac{2(K - 1)}{\gamma} + \frac{\gamma}{4} \sum_a p(a) (f(a) - g(a))^2.
$$

Actions with a small estimated gap are explored, and an action that the estimates undervalue costs
regret only in proportion to the error that the estimates make on it.

**Setting.** The actions form a finite type, with $K$ elements; it contains the action fixed as
best, so $K \ge 1$. The statements are about one round: the estimates $f$, the true rewards $g$ and
the law $p$ are fixed.

* `igw`: the inverse gap weights.
* `igw_spec`: they form a probability law with weight at least $1/K$ on the best estimated action.
* `regret_le`: the inequality above, for every true reward function and every comparison action.

## References

* N. Abe and P. M. Long, *Associative reinforcement learning using linear probabilistic concepts*,
  Proceedings of the Sixteenth International Conference on Machine Learning (1999).
* D. J. Foster and A. Rakhlin, *Beyond UCB: optimal and efficient contextual bandits with regression
  oracles*, Proceedings of the 37th International Conference on Machine Learning (2020), Lemma 3.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.InverseGapWeighting

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **The inverse gap weights: each action other than the best estimated one gets
$1/(K + \gamma \cdot \text{gap})$, and the best estimated one the rest.** For $\gamma$, estimates
$f$ on a finite set of $K$ actions and an action $\mathrm{best}$, the weight of
$a \ne \mathrm{best}$ is $1/(K + \gamma (f(\mathrm{best}) - f(a)))$ and the weight of
$\mathrm{best}$ is $1$ minus the sum of the others. For $\gamma > 0$ and an action $\mathrm{best}$
with a largest estimate, every denominator is at least $K$ and the weights form a probability law;
for other arguments the definition is the same formula.

Source: the weights of N. Abe and P. M. Long, *Associative reinforcement learning using linear
probabilistic concepts*, Proceedings of the Sixteenth International Conference on Machine
Learning (1999); introduced here as notation. -/
noncomputable def igw (γ : ℝ) (f : α → ℝ) (best : α) (a : α) : ℝ :=
  if a = best then 1 - ∑ x ∈ univ.erase best, 1 / (Fintype.card α + γ * (f best - f x))
  else 1 / (Fintype.card α + γ * (f best - f a))

omit [DecidableEq α] in
-- The number of actions is at least 1.
private theorem one_le_card (best : α) : (1 : ℝ) ≤ Fintype.card α := by
  exact_mod_cast Fintype.card_pos_iff.2 ⟨best⟩

omit [DecidableEq α] in
-- A weight 1/(K + γ gap) is at most 1/K and positive.
private theorem weight_mem {γ : ℝ} (hγ : 0 < γ) {f : α → ℝ} {best : α}
    (hbest : ∀ a, f a ≤ f best) (x : α) :
    0 < 1 / (Fintype.card α + γ * (f best - f x)) ∧
      1 / (Fintype.card α + γ * (f best - f x)) ≤ 1 / (Fintype.card α : ℝ) := by
  have hK := one_le_card (α := α) best
  have hg : 0 ≤ γ * (f best - f x) := mul_nonneg hγ.le (by linarith [hbest x])
  exact ⟨by positivity, one_div_le_one_div_of_le (by linarith) (by linarith)⟩

/-- **For $\gamma > 0$ and an action with a largest estimate fixed as best, the inverse gap
weights form a probability law with weight at least $1/K$ on the best estimated action.** For
$\gamma > 0$ and estimates $f$ with $f(a) \le f(\mathrm{best})$ for every action $a$, the weights
are nonnegative, they add up to $1$, and the weight of $\mathrm{best}$ is at least $1/K$.

Source: in substance, D. J. Foster and A. Rakhlin, *Beyond UCB: optimal and efficient contextual
bandits with regression oracles*, Proceedings of the 37th International Conference on Machine
Learning (2020), Lemma 3. Derived here: this statement. -/
theorem igw_spec {γ : ℝ} (hγ : 0 < γ) {f : α → ℝ} {best : α} (hbest : ∀ a, f a ≤ f best) :
    (∀ a, 0 ≤ igw γ f best a) ∧ ∑ a, igw γ f best a = 1 ∧
      1 / (Fintype.card α : ℝ) ≤ igw γ f best best := by
  have hK := one_le_card (α := α) best
  -- the weight left on `best` is at least 1/K
  have hbest' : 1 / (Fintype.card α : ℝ) ≤ igw γ f best best := by
    have hsum : ∑ x ∈ univ.erase best, 1 / (Fintype.card α + γ * (f best - f x)) ≤
        (Fintype.card α - 1) * (1 / (Fintype.card α : ℝ)) := by
      calc ∑ x ∈ univ.erase best, 1 / (Fintype.card α + γ * (f best - f x))
          ≤ ∑ _x ∈ univ.erase best, 1 / (Fintype.card α : ℝ) :=
            sum_le_sum fun x _ => (weight_mem hγ hbest x).2
        _ = (Fintype.card α - 1) * (1 / (Fintype.card α : ℝ)) := by
            rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
              Nat.cast_sub (Fintype.card_pos_iff.2 ⟨best⟩), Nat.cast_one]
    simp only [igw, ite_true]
    have : (Fintype.card α - 1) * (1 / (Fintype.card α : ℝ)) = 1 - 1 / Fintype.card α := by
      field_simp
    linarith
  refine ⟨fun a => ?_, ?_, hbest'⟩
  · by_cases ha : a = best
    · subst ha
      exact le_trans (by positivity) hbest'
    · simp only [igw, ha, ite_false]
      exact (weight_mem hγ hbest a).1.le
  · rw [← add_sum_erase _ _ (mem_univ best)]
    have : ∑ x ∈ univ.erase best, igw γ f best x =
        ∑ x ∈ univ.erase best, 1 / (Fintype.card α + γ * (f best - f x)) :=
      sum_congr rfl fun x hx => by simp [igw, ne_of_mem_erase hx]
    rw [this]
    simp only [igw, ite_true]
    ring

/-- **For $\gamma > 0$, estimates $f$ with a largest value at the action fixed as best, every true
reward function and every comparison action, the expected regret of the inverse gap weights is at
most $2(K - 1)/\gamma$ plus $\gamma/4$ times the expected squared error of the estimates.** For
$\gamma > 0$, estimates $f$ with $f(a) \le f(\mathrm{best})$ for every action $a$, true rewards $g$
and an action $a^*$, the weights $p$ satisfy

$$
\sum_a p(a) (g(a^*) - g(a))
  \le \frac{2(K - 1)}{\gamma} + \frac{\gamma}{4} \sum_a p(a) (f(a) - g(a))^2.
$$

Source: in substance, D. J. Foster and A. Rakhlin, *Beyond UCB: optimal and efficient contextual
bandits with regression oracles*, Proceedings of the 37th International Conference on Machine
Learning (2020), Lemma 3. Derived here: this statement. -/
theorem regret_le {γ : ℝ} (hγ : 0 < γ) {f : α → ℝ} {best : α} (hbest : ∀ a, f a ≤ f best)
    (g : α → ℝ) (a' : α) :
    ∑ a, igw γ f best a * (g a' - g a) ≤
      2 * (Fintype.card α - 1) / γ + γ / 4 * ∑ a, igw γ f best a * (f a - g a) ^ 2 := by
  obtain ⟨hp0, hp1, hpb⟩ := igw_spec hγ hbest
  set p := igw γ f best with hp
  set K : ℝ := (Fintype.card α : ℝ) with hKdef
  have hK : 1 ≤ K := one_le_card best
  -- the regret splits into the estimated gaps and the estimation errors
  have key : ∑ a, p a * (g a' - g a) = ∑ a, p a * (f best - f a) - (f best - f a') -
      (f a' - g a') + ∑ a, p a * (f a - g a) := by
    have e1 : ∑ a, p a * (g a' - g a) = g a' - ∑ a, p a * g a := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    have e2 : ∑ a, p a * (f best - f a) = f best - ∑ a, p a * f a := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
    have e3 : ∑ a, p a * (f a - g a) = ∑ a, p a * f a - ∑ a, p a * g a := by
      simp only [mul_sub, sum_sub_distrib]
    rw [e1, e2, e3]
    ring
  -- the mean estimated gap is at most (K - 1)/γ
  have hgap : ∑ a, p a * (f best - f a) ≤ (K - 1) / γ := by
    rw [← add_sum_erase _ _ (mem_univ best), sub_self, mul_zero, zero_add]
    calc ∑ x ∈ univ.erase best, p x * (f best - f x) ≤ ∑ _x ∈ univ.erase best, 1 / γ := by
          refine sum_le_sum fun x hx => ?_
          simp only [hp, igw, ne_of_mem_erase hx, ite_false]
          have hg : 0 ≤ f best - f x := by linarith [hbest x]
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by nlinarith) hγ]
          nlinarith
      _ = (K - 1) / γ := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
            Nat.cast_sub (Fintype.card_pos_iff.2 ⟨best⟩), Nat.cast_one]
          ring
  -- the weight of a' is at least 1/(K + γ gap(a'))
  have hpa : 1 / (K + γ * (f best - f a')) ≤ p a' := by
    by_cases ha : a' = best
    · subst ha
      simpa using hpb
    · simp only [hp, igw, ha, ite_false]
      exact le_rfl
  have hpa0 : 0 < p a' := lt_of_lt_of_le (weight_mem hγ hbest a').1 hpa
  -- the estimation errors cost at most (1 - p(a'))/(γ p(a'))
  set d := fun a => f a - g a with hd
  have herr : ∑ a, p a * d a - d a' - γ / 4 * ∑ a, p a * d a ^ 2 ≤
      (1 - p a') / (γ * p a') := by
    have s1 := add_sum_erase univ (fun a => p a * d a) (mem_univ a')
    have s2 := add_sum_erase univ (fun a => p a * d a ^ 2) (mem_univ a')
    have s3 := add_sum_erase univ p (mem_univ a')
    rw [hp1] at s3
    have hrest : ∑ a ∈ univ.erase a', (p a * d a - γ / 4 * (p a * d a ^ 2)) ≤
        ∑ a ∈ univ.erase a', p a / γ := by
      refine sum_le_sum fun a _ => ?_
      have := hp0 a
      rw [le_div_iff₀ hγ]
      nlinarith [sq_nonneg (γ * d a - 2)]
    have hrest' : ∑ a ∈ univ.erase a', p a / γ = (1 - p a') / γ := by
      rw [← sum_div]
      congr 1
      linarith
    have hone : -(1 - p a') * d a' - γ / 4 * (p a' * d a' ^ 2) ≤
        (1 - p a') ^ 2 / (γ * p a') := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((1 - p a') + γ * p a' * d a' / 2)]
    rw [sum_sub_distrib, ← mul_sum] at hrest
    have : (1 - p a') / γ + (1 - p a') ^ 2 / (γ * p a') = (1 - p a') / (γ * p a') := by
      field_simp
      ring
    have e2 : γ / 4 * ∑ a, p a * d a ^ 2 =
        γ / 4 * (p a' * d a' ^ 2) + γ / 4 * ∑ a ∈ univ.erase a', p a * d a ^ 2 := by
      rw [← s2]; ring
    have e1 : -(1 - p a') * d a' = p a' * d a' - d a' := by ring
    linarith
  -- 1/(γ p(a')) is at most (K + γ gap(a'))/γ
  have hinv : (1 - p a') / (γ * p a') ≤ (K - 1) / γ + (f best - f a') := by
    have hg : 0 ≤ f best - f a' := by linarith [hbest a']
    have h1 : 1 / p a' ≤ K + γ * (f best - f a') := by
      rw [div_le_iff₀ hpa0]
      rw [div_le_iff₀ (by nlinarith)] at hpa
      linarith
    have : (1 - p a') / (γ * p a') = (1 / p a' - 1) / γ := by
      field_simp
    rw [this, div_le_iff₀ hγ]
    have : ((K - 1) / γ + (f best - f a')) * γ = K - 1 + γ * (f best - f a') := by
      field_simp
    rw [this]
    linarith
  rw [key]
  have : (2 * (K - 1)) / γ = (K - 1) / γ + (K - 1) / γ := by ring
  rw [this]
  simp only [hd] at herr
  linarith

end Cslib.MachineLearning.Bandit.InverseGapWeighting
