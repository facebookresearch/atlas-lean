/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Optimization.PenaltyOnExcess
import MathlibExt.Analysis.Convex.LagrangeDuality

/-!
# A penalty on the excess over a budget: examples

Exact cases of the penalty on the excess over a budget, each theorem of the module called once:

* `three_options`: the costs $(100, 200, 400)$, the rewards $(1/2, 11/20, 4/5)$ and the budget
  $200$: $W_0 = 1/800$, the second option is the only best one above it, the third one is among the
  best ones at it, and no price on the whole cost makes the second option best;
* `nearly_best_at_three_options`: the bound $\eta/(W - W_0)$ on the excess is reached;
* `all_options_within_the_budget`: every option within the budget gives $W_0 = 0$;
* `one_option`: one option;
* `zero_gap_of_the_lagrangian`: for $W \ge W_0$ the Lagrange dual function of the problem with the
  constraint $\max(0, c_i - B) \le 0$ takes the value $-v$;
* `square_root_reward_at_one_half`: infinitely many options at the weight $1/2$;
* `two_options_with_random_cost`: the two penalties for a random cost.
-/

namespace MathlibExtTest.Analysis.Optimization.PenaltyOnExcess

open MathlibExt.Analysis.Optimization.PenaltyOnExcess
open scoped NNReal

-- The costs of three options.
private noncomputable def costs : Fin 3 → ℝ := ![100, 200, 400]

-- The rewards of three options.
private noncomputable def rewards : Fin 3 → ℝ := ![1 / 2, 11 / 20, 4 / 5]

-- With the budget `200`, the largest reward within the budget is `11 / 20`.
private theorem largest_within :
    IsGreatest {x | ∃ i, costs i ≤ 200 ∧ rewards i = x} (11 / 20) := by
  refine ⟨⟨1, by norm_num [costs], by norm_num [rewards]⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  revert hi
  fin_cases i <;> norm_num [costs, rewards]

-- The threshold of the three options is `1 / 800`.
private theorem threshold_three : threshold costs rewards 200 (11 / 20) = 1 / 800 := by
  unfold threshold
  have h : Finset.univ.sup' Finset.univ_nonempty
      (fun i => if (200 : ℝ) < costs i then (rewards i - 11 / 20) / (costs i - 200) else 0) =
      1 / 800 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
    · fin_cases i <;> norm_num [costs, rewards]
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ 2))
      norm_num [costs, rewards]
  rw [h]
  norm_num

/-- **For the costs $(100, 200, 400)$, the rewards $(1/2, 11/20, 4/5)$ and the budget $200$, the
threshold weight is $1/800$, for every weight above it the second option is the only one with the
largest penalized reward, at the threshold the third option is among the best ones, and no price
$\mu \ge 0$ on the whole cost makes the second option best.** Let the options $0, 1, 2$ have the
costs $100, 200, 400$ and the rewards $1/2, 11/20, 4/5$, let the budget be $200$, so that the
largest reward within it is $11/20$, and let $p_W(i) = r_i - W\max(0, c_i - 200)$. Then:

1. the threshold is $W_0 = \max(0, (4/5 - 11/20)/(400 - 200)) = 1/800$;
2. for every $W > 1/800$, an option $i$ has $p_W(j) \le p_W(i)$ for every $j$ exactly when $i = 1$;
3. $p_{1/800}(j) \le p_{1/800}(2)$ for every $j$;
4. for every $\mu \ge 0$ some option $j$ has $r_1 - \mu c_1 < r_j - \mu c_j$. -/
theorem three_options :
    threshold costs rewards 200 (11 / 20) = 1 / 800 ∧
    (∀ W : ℝ, 1 / 800 < W → ∀ i,
      (∀ j, penalized costs rewards 200 W j ≤ penalized costs rewards 200 W i) ↔ i = 1) ∧
    (∀ j, penalized costs rewards 200 (1 / 800) j ≤ penalized costs rewards 200 (1 / 800) 2) ∧
    (∀ μ : ℝ, 0 ≤ μ → ∃ j, rewards 1 - μ * costs 1 < rewards j - μ * costs j) := by
  have h2 := best_options_keep_the_budget largest_within
  refine ⟨threshold_three, fun W hW i => ?_, fun j => ?_, fun μ hμ => ?_⟩
  · rw [h2.1 W (by rw [threshold_three]; exact hW) i]
    fin_cases i <;> norm_num [costs, rewards]
  · obtain ⟨k, hk, hbest⟩ := h2.2 (by rw [threshold_three]; norm_num)
    have hk2 : k = 2 := by
      revert hk
      fin_cases k <;> norm_num [costs]
    rw [threshold_three] at hbest
    rw [← hk2]
    exact hbest j
  · rcases le_or_gt μ (1 / 2000) with h | h
    · exact ⟨2, by norm_num [costs, rewards]; linarith⟩
    · exact ⟨0, by norm_num [costs, rewards]; linarith⟩

/-- **For the costs $(100, 200, 400)$, the rewards $(1/2, 11/20, 4/5)$, the budget $200$, the weight
$1/400$ and $\eta = 1/4$, the third option has the penalized reward $3/10 = 11/20 - 1/4$ and the
excess $200$, which is the bound $\eta/(W - W_0)$.** With the options of the preceding example and
$p_W(i) = r_i - W\max(0, c_i - 200)$: $p_{1/400}(2) = 3/10$,
$\max(0, 400 - 200) \le (1/4)/(1/400 - W_0)$, and $\max(0, 400 - 200) = 200$, where $W_0 = 1/800$
and $(1/4)/(1/400 - 1/800) = 200$. -/
theorem nearly_best_at_three_options :
    penalized costs rewards 200 (1 / 400) 2 = 3 / 10 ∧
    max 0 (costs 2 - 200) ≤ (1 / 4) / (1 / 400 - threshold costs rewards 200 (11 / 20)) ∧
    max 0 (costs 2 - 200) = 200 := by
  have h3 := nearly_best_options (i := 2) (η := 1 / 4) (W := 1 / 400) largest_within
    (by rw [threshold_three]; norm_num) (by norm_num [penalized, costs, rewards])
  refine ⟨by norm_num [penalized, costs, rewards], h3.1, by norm_num [costs]⟩

/-- **For $n \ge 1$ options that are all within a budget $B$, the threshold weight is $0$, and
already the weight $0$ gives the largest reward within the budget as the largest penalized reward.**
Let $n \ge 1$, let the options $i < n$ have real costs $c_i \le B$ and real rewards $r_i$, and let
$v$ be the largest reward among the options with $c_i \le B$. Then the threshold $W_0$ is $0$, and
$v$ is the largest of the numbers $r_i - 0 \cdot \max(0, c_i - B)$. -/
theorem all_options_within_the_budget {n : ℕ} [NeZero n] {c r : Fin n → ℝ} {B v : ℝ}
    (hv : IsGreatest {x | ∃ i, c i ≤ B ∧ r i = x} v) (hc : ∀ i, c i ≤ B) :
    threshold c r B v = 0 ∧ IsGreatest (Set.range (penalized c r B 0)) v := by
  have h0 : threshold c r B v = 0 := by
    unfold threshold
    have : Finset.univ.sup' Finset.univ_nonempty
        (fun i => if B < c i then (r i - v) / (c i - B) else 0) = 0 := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
      · rw [ite_eq_right (not_lt.2 (hc i))]
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ 0))
        rw [ite_eq_right (not_lt.2 (hc 0))]
    rw [this, max_self]
  exact ⟨h0, ((largest_penalized_reward_iff hv le_rfl).2.2).2 h0.le⟩

/-- **For one option within the budget, its reward is its largest penalized reward for every weight
$W \ge 0$.** Let one option have the real cost $c$ and the real reward $r$, let $B \ge c$ be a real
budget and $W \ge 0$. Then $r$ is the largest of the penalized rewards $r - W\max(0, c - B)$, that
is, of the one number $r$. -/
theorem one_option (c r B : ℝ) (hc : c ≤ B) (W : ℝ) (hW : 0 ≤ W) :
    IsGreatest (Set.range (penalized (fun _ : Unit => c) (fun _ => r) B W)) r := by
  have hv : IsGreatest {x | ∃ _ : Unit, c ≤ B ∧ r = x} r :=
    ⟨⟨(), hc, rfl⟩, by rintro _ ⟨_, -, rfl⟩; exact le_rfl⟩
  have h := largest_penalized_reward_iff (c := fun _ : Unit => c) (r := fun _ => r) hv hW
  refine h.2.2.2 ?_
  unfold threshold
  simp [not_lt.2 hc, hW]

/-- **For $n \ge 1$ options with real costs and rewards, a budget $B$ at least the smallest cost and
a weight $W \ge W_0$, the Lagrange dual function of the problem of maximizing the reward subject to
$\max(0, c_i - B) \le 0$ takes at $W$ the value $-v$, the opposite of the largest reward within the
budget.** Let $n \ge 1$, let the options $i < n$ have real costs $c_i$ and rewards $r_i$, let $B$ be
a real budget with $c_i \le B$ for some $i$ and $v$ the largest reward among the options with
$c_i \le B$. Consider the problem of minimizing $-r_i$ over the options subject to the one
constraint $\max(0, c_i - B) \le 0$, with the Lagrangian $L(i, W) = -r_i + W\max(0, c_i - B)$ and
the dual function $g(W) = \inf_i L(i, W)$ in the extended reals. Then $g(W) = -v$ for every
$W \ge W_0$: the bound $g(W) \le -v$ by the lower bound property of the dual function, and
$g(W) \ge -v$ by the threshold. -/
theorem zero_gap_of_the_lagrangian {n : ℕ} [NeZero n] {c r : Fin n → ℝ} {B v W : ℝ}
    (hv : IsGreatest {x | ∃ i, c i ≤ B ∧ r i = x} v) (hW : threshold c r B v ≤ W) :
    MathlibExt.Analysis.Convex.LagrangeDuality.dualFunction Set.univ (fun i => -r i)
      (fun (_ : Unit) i => max 0 (c i - B)) (fun _ => W) = ((-v : ℝ) : EReal) := by
  have hW0 : 0 ≤ W := (le_max_left _ _).trans hW
  obtain ⟨i0, hi0, hri0⟩ := hv.1
  have hfeas : ∀ _ : Unit, max 0 (c i0 - B) ≤ 0 := fun _ => by
    rw [max_eq_left (by linarith)]
  refine le_antisymm ?_ ?_
  · have := MathlibExt.Analysis.Convex.LagrangeDuality.dualFunction_le_of_feasible
      (D := Set.univ) (f₀ := fun i => -r i) (f := fun (_ : Unit) i => max 0 (c i - B))
      (μ := fun (_ : Unit) => W)
      (fun _ => hW0) (Set.mem_univ i0) hfeas
    rwa [hri0] at this
  · have hle := ((largest_penalized_reward_iff hv hW0).2.2).2 hW
    refine le_iInf₂ fun i _ => EReal.coe_le_coe_iff.2 ?_
    have := hle.2 ⟨i, rfl⟩
    simp only [MathlibExt.Analysis.Convex.LagrangeDuality.lagrangian, Finset.univ_unique,
      Finset.sum_singleton]
    unfold penalized at this
    linarith

/-- **For the options $x \ge 0$ with the cost $x$, the reward $\sqrt x$, the budget $0$ and the
weight $1/2$, the only option with the largest penalized reward $\sqrt x - x/2$ is $x = 1$, and
every penalized reward is at most $1/2$.** For $x \ge 0$ let
$p(x) = \sqrt x - \frac{1}{2}\max(0, x - 0)$. Then $p(y) \le p(x)$ for every $y \ge 0$ exactly when
$x = 1$, and $p(x) \le 1/2$. -/
theorem square_root_reward_at_one_half (x : ℝ≥0) :
    ((∀ y : ℝ≥0, penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 (1 / 2) y ≤
      penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 (1 / 2) x) ↔ (x : ℝ) = 1) ∧
    penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 (1 / 2) x ≤ 1 / 2 := by
  have h := (infinitely_many_options.2.1 (1 / 2) (by norm_num) x)
  have e1 : (1 : ℝ) / (4 * (1 / 2) ^ 2) = 1 := by norm_num
  have e2 : (1 : ℝ) / (4 * (1 / 2)) = 1 / 2 := by norm_num
  rw [e1, e2] at h
  exact h

/-- **For the budget $200$, an option with the cost $0$ or $400$ with probability $1/2$ each and the
reward $4/5$, and an option with the sure cost $200$ and the reward $11/20$, the penalty on the
excess of the mean cost prefers the first option for every real weight, and the penalty on the mean
of the excess prefers the second one exactly when the weight is above $1/400$.** Let $T$ take the
values $0$ and $400$ with probability $1/2$ each, under the uniform law on two outcomes. Then
$11/20 < 4/5 - W\max(0, E T - 200)$ for every real $W$, and $4/5 - W E\max(0, T - 200) < 11/20$
exactly when $W > 1/400$. -/
theorem two_options_with_random_cost :
    (∀ W : ℝ, (11 / 20 : ℝ) < 4 / 5 - W * max 0
      (∫ b, (if b then (400 : ℝ) else 0) ∂(ProbabilityTheory.uniformOn (Set.univ : Set Bool))
        - 200)) ∧
    (∀ W : ℝ, (4 / 5 : ℝ) - W * ∫ b, max 0 ((if b then (400 : ℝ) else 0) - 200)
        ∂(ProbabilityTheory.uniformOn (Set.univ : Set Bool)) < 11 / 20 ↔ 1 / 400 < W) := by
  have h := excess_of_the_mean_cost (μ := ProbabilityTheory.uniformOn (Set.univ : Set Bool))
    (T := fun b => if b then (400 : ℝ) else 0) MeasureTheory.Integrable.of_finite 200
  refine ⟨fun W => ?_, fun W => ?_⟩
  · have := h.2.1 W
    simp only [sub_self, max_self, mul_zero, sub_zero] at this
    exact this
  · have := h.2.2 W
    simp only [sub_self, max_self, mul_zero, sub_zero] at this
    exact this

end MathlibExtTest.Analysis.Optimization.PenaltyOnExcess
