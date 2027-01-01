/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Buying a discount card online at the break-even point, and why no rule does better

**Question.** A traveller pays the full fare $1$ per unit of time of a season whose length $x$ is
not given in advance. At any time the traveller may buy, once, a discount card at price $B > 0$
that cuts the fare to $\beta \in [0, 1)$ for the rest of the season; the card never expires. When
should the card be bought?

Until the season ends, the traveller has seen only that it goes on; so a deterministic rule is a
threshold $\theta \in [0, \infty]$: buy when the spending at full fare reaches $\theta$, if the
season lasts longer. With hindsight, the best cost is that of never buying or of buying at once.

* `cost`, `opt`: the cost of the threshold rule $\theta$ and the best cost in hindsight.
* `opt_le_cost`: for $\beta \le 1$, no threshold rule pays less than the smaller of $x$ and
  $B + \beta x$; never buying pays $x$, and buying at once pays $B + \beta x$ when $x > 0$.
* `cost_le_mul_opt`: for $B > 0$ and $0 \le \beta < 1$, the rule that buys at spending
  $B/(1 - \beta)$ pays at most $2 - \beta$ times the best cost, for every length of the season.
* `exists_mul_opt_lt_cost`: for $B > 0$ and $0 \le \beta < 1$, every threshold
  $\theta \in [0, \infty]$ and every $c < 2 - \beta$, some season makes the rule pay more than $c$
  times the best cost.

**Reading.** The competitive ratio of deterministic rules is $2 - \beta$, attained by buying at
the break-even spending $B/(1 - \beta)$. With $\beta = 0$ this is the continuous ski rental, with
ratio $2$.

## References

* R. Fleischer, *On the Bahncard problem*, Theoretical Computer Science 268 (2001), 161–174.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.DiscountCard

open scoped ENNReal

/-- **Cost of a threshold rule.** For a card price $B$, a discounted fare $\beta$, a threshold
$\theta \in [0, \infty]$ and a season of length $x$, the rule pays the full fare until its spending
reaches $\theta$; if the season lasts longer, it buys the card and pays $\beta$ per unit of time
for the rest of the season. So the cost is $x$ when $x \le \theta$, and
$\theta + B + \beta (x - \theta)$ otherwise. The threshold $\theta = 0$ buys at once, and
$\theta = \infty$ never buys.

Source: introduced here. -/
noncomputable def cost (B β : ℝ) (θ : ℝ≥0∞) (x : ℝ) : ℝ :=
  if θ ≠ ⊤ ∧ θ.toReal < x then θ.toReal + B + β * (x - θ.toReal) else x

/-- **The smaller of the costs of never buying and of buying at once.** For a card price $B$, a
discounted fare $\beta$ and a season of length $x$, the smaller of the costs $x$ of never buying and
$B + \beta x$ of buying at once. For $B \ge 0$, $0 \le \beta \le 1$ and $x \ge 0$ it is the best
cost in hindsight; for other real numbers it is only this formula.

Source: introduced here. -/
noncomputable def opt (B β x : ℝ) : ℝ := min x (B + β * x)

/-- **For $\beta \le 1$, no threshold rule pays less than the smaller of $x$ and $B + \beta x$; the
rule that never buys pays $x$, and for $x > 0$ the rule that buys at once pays $B + \beta x$.** Let
$\beta \le 1$, and let $B$ and $x$ be real numbers. For every threshold $\theta \in [0, \infty]$ the
cost of the rule $\theta$ on a season of length $x$ is at least the smaller of $x$ and
$B + \beta x$; the rule that never buys pays $x$, and for $x > 0$ the rule that buys at once pays
$B + \beta x$. So for $B \ge 0$, $0 \le \beta \le 1$ and $x \ge 0$ the smaller of the two numbers is
the best cost in hindsight.

Source: derived here. -/
theorem opt_le_cost {B β x : ℝ} (hβ1 : β ≤ 1) (θ : ℝ≥0∞) :
    opt B β x ≤ cost B β θ x ∧ cost B β ⊤ x = x ∧ (0 < x → cost B β 0 x = B + β * x) := by
  refine ⟨?_, by simp [cost], fun hx0 => by simp [cost, hx0]⟩
  unfold cost opt
  split_ifs with h
  · have ht : 0 ≤ θ.toReal := ENNReal.toReal_nonneg
    exact (min_le_right _ _).trans (by nlinarith)
  · exact min_le_left _ _

/-- **For $B > 0$ and $0 \le \beta < 1$, the rule that buys at spending $B/(1 - \beta)$ pays at
most $2 - \beta$ times the best cost in hindsight.** Let $B > 0$ and $0 \le \beta < 1$. For every
season of length $x \ge 0$, the rule that buys the card when its spending at full fare reaches
$B/(1 - \beta)$ pays at most $(2 - \beta)$ times the best cost in hindsight.

Source: R. Fleischer, *On the Bahncard problem*, Theoretical Computer Science 268 (2001), in
substance for a card that expires; the version without expiry is derived here. -/
theorem cost_le_mul_opt {B β x : ℝ} (hB : 0 < B) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hx : 0 ≤ x) :
    cost B β (ENNReal.ofReal (B / (1 - β))) x ≤ (2 - β) * opt B β x := by
  have h1β : 0 < 1 - β := by linarith
  have ht : B / (1 - β) * (1 - β) = B := div_mul_cancel₀ B h1β.ne'
  have htn : 0 ≤ B / (1 - β) := by positivity
  unfold cost opt
  rw [ENNReal.toReal_ofReal htn]
  split_ifs with h
  · have hx' : B + β * x ≤ x := by nlinarith [h.2]
    rw [min_eq_right hx']
    nlinarith [h.2]
  · have hxt : x ≤ B / (1 - β) := by
      by_contra hc
      exact h ⟨ENNReal.ofReal_ne_top, lt_of_not_ge hc⟩
    have hx' : x ≤ B + β * x := by nlinarith
    rw [min_eq_left hx']
    nlinarith

/-- **For $B > 0$, $0 \le \beta < 1$, every threshold $\theta \in [0, \infty]$ and every
$c < 2 - \beta$ some season length $x > 0$ makes the rule pay more than $c$ times the best cost in
hindsight.** Let $B > 0$ and $0 \le \beta < 1$. For
every threshold $\theta \in [0, \infty]$ and every real $c < 2 - \beta$ there is a season of length
$x > 0$ on which the threshold rule $\theta$ pays more than $c$ times the best cost in hindsight.
So no deterministic rule has a competitive ratio below $2 - \beta$.

Source: R. Fleischer, *On the Bahncard problem*, Theoretical Computer Science 268 (2001), in
substance for a card that expires; the version without expiry is derived here. -/
theorem exists_mul_opt_lt_cost {B β c : ℝ} (hB : 0 < B) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (θ : ℝ≥0∞) (hc : c < 2 - β) : ∃ x, 0 < x ∧ c * opt B β x < cost B β θ x := by
  have hopt : ∀ x, 0 < x → 0 < opt B β x := fun x hx =>
    lt_min hx (by positivity)
  by_cases hθ : θ = ⊤
  · -- The rule never buys: as the season grows, the ratio tends to `1/β` for `β > 0` and grows
    -- without bound for `β = 0`.
    have hcβ : c * β < 1 := by nlinarith
    by_cases hc0 : c ≤ 0
    · exact ⟨1, one_pos, by
        simp only [cost, hθ, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        nlinarith [hopt 1 one_pos]⟩
    have hc0' : 0 < c := lt_of_not_ge hc0
    refine ⟨c * B / (1 - c * β) + 1, add_pos_of_nonneg_of_pos
      (div_nonneg (mul_nonneg hc0'.le hB.le) (by linarith)) one_pos, ?_⟩
    simp only [cost, hθ, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    have h1 : c * opt B β (c * B / (1 - c * β) + 1) ≤
        c * (B + β * (c * B / (1 - c * β) + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have h2 : c * B / (1 - c * β) * (1 - c * β) = c * B :=
      div_mul_cancel₀ _ (by linarith)
    nlinarith
  · -- The rule buys at `t`: a season just longer than `t` costs about `t + B`.
    set t := θ.toReal
    have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
    set m := min t (B + β * t)
    have hm0 : 0 ≤ m := le_min ht0 (by positivity)
    -- `c m < t + B`.
    have hm : c * m < t + B := by
      have h2 : (2 - β) * m ≤ t + B := by
        rcases le_total t (B + β * t) with h | h
        · rw [show m = t from min_eq_left h]
          nlinarith
        · rw [show m = B + β * t from min_eq_right h]
          nlinarith
      rcases hm0.eq_or_lt with h | h
      · rw [← h]
        linarith
      · nlinarith
    have hcost : ∀ δ, 0 < δ → t + B ≤ cost B β θ (t + δ) := fun δ hδ => by
      unfold cost
      split_ifs with hcond
      · nlinarith
      · exact absurd ⟨hθ, by linarith⟩ hcond
    have hoptle : ∀ δ, 0 < δ → opt B β (t + δ) ≤ m + δ := fun δ hδ => by
      unfold opt
      rw [← min_add_add_right]
      exact min_le_min le_rfl (by nlinarith)
    by_cases hc0 : c ≤ 0
    · refine ⟨t + 1, by linarith, ?_⟩
      have := hcost 1 one_pos
      nlinarith [hopt (t + 1) (by linarith)]
    · replace hc0 : 0 < c := lt_of_not_ge hc0
      set δ := (t + B - c * m) / (2 * c)
      have hδ : 0 < δ := by positivity
      have hcδ : c * δ = (t + B - c * m) / 2 := by
        simp only [δ]
        field_simp
      refine ⟨t + δ, by linarith, ?_⟩
      calc c * opt B β (t + δ) ≤ c * (m + δ) :=
            mul_le_mul_of_nonneg_left (hoptle δ hδ) hc0.le
        _ < t + B := by nlinarith
        _ ≤ cost B β θ (t + δ) := hcost δ hδ

end Cslib.Algorithms.Lean.Online.DiscountCard
