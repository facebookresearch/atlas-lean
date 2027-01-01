/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Notation

/-!
# A penalty on the excess over a budget

An answer should not cost more than a budget $B$, for instance a number of tokens. One subtracts
from its reward $W$ times the excess of its cost over $B$. How large must the weight $W$ be, and
does the budget then hold for the option taken?

There are finitely many options $i$, each with a cost $c_i$ and a reward $r_i$ that are fixed real
numbers known to the one who chooses, and a budget $B$ at least the smallest cost. Let $v$ be the
largest reward among the options with $c_i \le B$. For a weight $W \ge 0$ the penalized reward of
$i$ is $r_i - W\max(0, c_i - B)$, and the option taken is one with the largest penalized reward. Let
$W_0$ be the largest of $0$ and of the ratios $(r_i - v)/(c_i - B)$ over the options with $c_i > B$.
For an option used many times with a random cost $T$, drawn afresh at each use, the excess can be
taken of the mean cost, $\max(0, E T - B)$, or as the mean of the excess, $E\max(0, T - B)$.

* `penalized`: the penalized reward $r_i - W\max(0, c_i - B)$.
* `threshold`: the threshold weight $W_0$.
* `largest_penalized_reward_iff`: for finitely many options, a budget $B$ at least the smallest cost
  and $W \ge 0$, the largest penalized reward is at least $v$, and it is $v$ exactly when
  $W \ge W_0$.
* `best_options_keep_the_budget`: in the same setting, for $W > W_0$ the options with the largest
  penalized reward are exactly the options within the budget with the reward $v$, and at
  $W = W_0 > 0$ some option over the budget is among them.
* `nearly_best_options`: in the same setting, for $W > W_0$ and a real $\eta$, an option with a
  penalized reward at least $v - \eta$ exceeds the budget by at most $\eta/(W - W_0)$ and has a
  reward at least $v - \eta$.
* `infinitely_many_options`: for the options $x \ge 0$ with the cost $x$, the reward $\sqrt x$ and
  the budget $0$, every best option for a weight $W \ge 0$ is over the budget, for $W > 0$ the only
  best option has the cost $1/(4W^2)$, and this cost tends to $0$ as $W \to \infty$.
* `excess_of_the_mean_cost`: for a random cost with a finite mean,
  $\max(0, E T - B) \le E\max(0, T - B)$, and an example in which the two penalties prefer different
  options.

**Reading.** For finitely many options with known costs and rewards and a budget $B$ at least the
smallest cost, a finite weight is enough: for $W > W_0$ the budget holds for the option taken, and
it has the largest reward $v$ within the budget. The threshold $W_0$ depends on the best trade of
reward for excess, $(r_i - v)/(c_i - B)$, not on the rewards alone. Unlike a price on the whole
cost, which takes an option with the largest $r_i - \mu c_i$ for a price $\mu \ge 0$, with the
penalty on the excess and $W > W_0$ the options with the largest penalized reward are exactly the
options that are best within the budget: with the costs $(100, 200, 400)$, the rewards
$(1/2, 11/20, 4/5)$ and $B = 200$, it takes the second option for every $W > 1/800$, while no price
$\mu \ge 0$ makes the second option one with the largest $r_i - \mu c_i$. For finitely many options,
a budget $B$ at least the smallest cost and $W > W_0$, with $v$ and $W_0$ computed from the true
rewards, an option with the largest penalized reward computed from the true costs and from estimates
of the rewards that are each within $\delta$ of the true rewards exceeds the budget by at most
$2\delta/(W - W_0)$ and has a reward at least $v - 2\delta$ (not formalized; it follows from the
bound for nearly best options with $\eta = 2\delta$). With infinitely many options this can fail:
for the costs $x \ge 0$, the rewards $\sqrt x$ and $B = 0$, no weight $W \ge 0$ has a best option
within the budget. For an option with a random cost $T$ with a finite mean and a weight $W \ge 0$,
the penalty on the excess of the mean cost is at most the penalty on the mean of the excess, and the
two can prefer different options, as in the example with the budget $200$.

**Not claimed:** how to find $W_0$ when the rewards are not known, several budgets at once, and the
dynamics of training with the penalized reward.

## References

* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004 (not read;
  unverified).
* W. I. Zangwill, *Non-linear programming via penalty functions*, Management Science 13 (1967),
  344–358 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Analysis.Optimization.PenaltyOnExcess

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

variable {ι : Type*}

/-- **The penalized reward.** For real costs $c_i$ and rewards $r_i$ of the options $i$, a real
budget $B$ and a real weight $W$, the penalized reward of the option $i$ is
$r_i - W\max(0, c_i - B)$: the reward minus $W$ times the excess of the cost over the budget.

Source: introduced here. -/
noncomputable def penalized (c r : ι → ℝ) (B W : ℝ) (i : ι) : ℝ := r i - W * max 0 (c i - B)

/-- **The threshold weight.** For finitely many options $i$, at least one, with real costs $c_i$ and
rewards $r_i$, a real budget $B$ and a real number $v$, the threshold $W_0$ is the largest of $0$
and of the ratios $(r_i - v)/(c_i - B)$ over the options with $c_i > B$.

Source: introduced here. -/
noncomputable def threshold [Fintype ι] [Nonempty ι] (c r : ι → ℝ) (B v : ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty
    fun i => if B < c i then (r i - v) / (c i - B) else 0)

-- The ratio of an option enters the threshold.
private theorem ratio_le_threshold [Fintype ι] [Nonempty ι] (c r : ι → ℝ) (B v : ℝ) (i : ι) :
    (if B < c i then (r i - v) / (c i - B) else 0) ≤ threshold c r B v :=
  (Finset.le_sup' (fun i => if B < c i then (r i - v) / (c i - B) else 0)
    (Finset.mem_univ i)).trans (le_max_right _ _)

-- At or above the threshold, no option has a penalized reward above `v`.
private theorem penalized_le [Fintype ι] [Nonempty ι] {c r : ι → ℝ} {B v W : ℝ}
    (hv : IsGreatest {x | ∃ i, c i ≤ B ∧ r i = x} v) (hW : threshold c r B v ≤ W) (i : ι) :
    penalized c r B W i ≤ v := by
  unfold penalized
  by_cases h : B < c i
  · have hr := (ratio_le_threshold c r B v i).trans hW
    rw [ite_eq_left h, div_le_iff₀ (by linarith)] at hr
    rw [max_eq_right (by linarith)]
    linarith
  · push Not at h
    rw [max_eq_left (by linarith), mul_zero, sub_zero]
    exact hv.2 ⟨i, h, rfl⟩

-- Above the threshold, an option over the budget has a penalized reward below `v`.
private theorem penalized_lt [Fintype ι] [Nonempty ι] {c r : ι → ℝ} {B v W : ℝ}
    (hW : threshold c r B v < W) {i : ι} (h : B < c i) : penalized c r B W i < v := by
  unfold penalized
  have hr := ratio_le_threshold c r B v i
  rw [ite_eq_left h, div_le_iff₀ (by linarith)] at hr
  rw [max_eq_right (by linarith)]
  have : threshold c r B v * (c i - B) < W * (c i - B) :=
    mul_lt_mul_of_pos_right hW (by linarith)
  linarith

-- An option within the budget has its reward as penalized reward.
private theorem penalized_of_le {c r : ι → ℝ} {B W : ℝ} {i : ι} (h : c i ≤ B) :
    penalized c r B W i = r i := by
  simp [penalized, max_eq_left (show c i - B ≤ 0 by linarith)]

/-- **For finitely many options with real costs and rewards, a budget $B$ at least the smallest cost
and a weight $W \ge 0$, the largest penalized reward $\max_i (r_i - W\max(0, c_i - B))$ is at least
the largest reward $v$ within the budget, and it equals $v$ exactly when $W \ge W_0$.** Let $I$ be a
finite set of options, each option $i$ with a real cost $c_i$ and a real reward $r_i$, and let $B$
be a real budget with $c_i \le B$ for some $i$. Let $v$ be the largest reward among the options with
$c_i \le B$. For a real weight $W$, the penalized reward of $i$ is
$p_W(i) = r_i - W\max(0, c_i - B)$, and $W_0$ is the largest of $0$ and of the ratios
$(r_i - v)/(c_i - B)$ over the options with $c_i > B$. Let $W \ge 0$. Then:

1. $W_0 \ge 0$;
2. some option $i$ with $c_i \le B$ has $p_W(i) = v$;
3. $v$ is the largest of the penalized rewards $p_W(i)$ exactly when $W \ge W_0$.

Source: derived here, except that the bound from below by $v$ of the largest penalized reward for
every $W \ge 0$, a consequence of item 2, is the lower bound property of the dual function, with the
options as domain, the objective $-r_i$, the one constraint $\max(0, c_i - B) \le 0$ and the
multiplier $W$: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press,
2004, §5.1.3, eq. (5.2) (not read; unverified). The threshold $W_0$ and item 3 are derived here.
Background: W. I. Zangwill, *Non-linear programming via penalty functions*, Management Science 13
(1967), 344–358 (not read; unverified). -/
theorem largest_penalized_reward_iff [Fintype ι] [Nonempty ι] {c r : ι → ℝ} {B v W : ℝ}
    (hv : IsGreatest {x | ∃ i, c i ≤ B ∧ r i = x} v) (hW : 0 ≤ W) :
    0 ≤ threshold c r B v ∧ (∃ i, c i ≤ B ∧ penalized c r B W i = v) ∧
    (IsGreatest (Set.range (penalized c r B W)) v ↔ threshold c r B v ≤ W) := by
  obtain ⟨i0, hi0, hri0⟩ := hv.1
  refine ⟨le_max_left _ _, ⟨i0, hi0, by rw [penalized_of_le hi0, hri0]⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine max_le hW (Finset.sup'_le _ _ fun i _ => ?_)
    split_ifs with hc
    · rw [div_le_iff₀ (by linarith)]
      have := h.2 ⟨i, rfl⟩
      unfold penalized at this
      rw [max_eq_right (by linarith)] at this
      linarith
    · exact hW
  · exact ⟨⟨i0, by rw [penalized_of_le hi0, hri0]⟩, by
      rintro _ ⟨i, rfl⟩
      exact penalized_le hv h i⟩

/-- **For finitely many options with real costs and rewards, a budget $B$ at least the smallest cost
and a weight $W > W_0$, the options with the largest penalized reward are exactly the options within
the budget with the largest reward $v$ within it, and at $W = W_0 > 0$ some option over the budget
is among the options with the largest penalized reward.** Let $I$ be a finite set of options, each
option $i$ with a real cost $c_i$ and a real reward $r_i$, and let $B$ be a real budget with
$c_i \le B$ for some $i$. Let $v$ be the largest reward among the options with $c_i \le B$. For a
real weight $W$, the penalized reward of $i$ is $p_W(i) = r_i - W\max(0, c_i - B)$, and $W_0$ is the
largest of $0$ and of the ratios $(r_i - v)/(c_i - B)$ over the options with $c_i > B$. Then:

1. for every $W > W_0$, an option $i$ has $p_W(j) \le p_W(i)$ for every $j$ exactly when $c_i \le B$
   and $r_i = v$;
2. if $W_0 > 0$, some option $i$ with $c_i > B$ has $p_{W_0}(j) \le p_{W_0}(i)$ for every $j$.

Source: derived here. Background: W. I. Zangwill, *Non-linear programming via penalty functions*,
Management Science 13 (1967), 344–358 (not read; unverified). -/
theorem best_options_keep_the_budget [Fintype ι] [Nonempty ι] {c r : ι → ℝ} {B v : ℝ}
    (hv : IsGreatest {x | ∃ i, c i ≤ B ∧ r i = x} v) :
    (∀ W, threshold c r B v < W → ∀ i,
      (∀ j, penalized c r B W j ≤ penalized c r B W i) ↔ c i ≤ B ∧ r i = v) ∧
    (0 < threshold c r B v → ∃ i, B < c i ∧
      ∀ j, penalized c r B (threshold c r B v) j ≤ penalized c r B (threshold c r B v) i) := by
  obtain ⟨⟨i0, hi0, hri0⟩, hub⟩ := hv
  refine ⟨fun W hW i => ⟨fun h => ?_, fun ⟨hc, hr⟩ j => ?_⟩, fun h0 => ?_⟩
  · have h1 := h i0
    rw [penalized_of_le hi0, hri0] at h1
    by_cases hc : B < c i
    · exact absurd (penalized_lt hW hc) (not_lt.2 h1)
    · push Not at hc
      rw [penalized_of_le hc] at h1
      exact ⟨hc, le_antisymm (hub ⟨i, hc, rfl⟩) h1⟩
  · rw [penalized_of_le hc, hr]
    exact penalized_le ⟨⟨i0, hi0, hri0⟩, hub⟩ hW.le j
  · -- the threshold is the ratio of some option over the budget
    set g := fun i => if B < c i then (r i - v) / (c i - B) else 0 with hg
    have hS : threshold c r B v = Finset.univ.sup' Finset.univ_nonempty g := by
      unfold threshold at h0 ⊢
      rcases le_total (Finset.univ.sup' Finset.univ_nonempty g) 0 with h | h
      · rw [max_eq_left h] at h0
        exact absurd h0 (lt_irrefl 0)
      · exact max_eq_right h
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
    have hgi : 0 < g i := by rw [← hi, ← hS]; exact h0
    have hc : B < c i := by
      by_contra hc
      simp [hg, hc] at hgi
    refine ⟨i, hc, fun j => (penalized_le ⟨⟨i0, hi0, hri0⟩, hub⟩ le_rfl j).trans_eq ?_⟩
    unfold penalized
    rw [max_eq_right (by linarith), hS, hi]
    simp only [hg, ite_eq_left hc]
    field_simp
    ring

/-- **For finitely many options with real costs and rewards, a budget $B$ at least the smallest
cost, a weight $W > W_0$ and a real number $\eta$, every option with a penalized reward at least
$v - \eta$ exceeds the budget by at most $\eta/(W - W_0)$ and has a reward at least $v - \eta$.**
Let $I$ be a finite set of options, each option $i$ with a real cost $c_i$ and a real reward $r_i$,
and let $B$ be a real budget with $c_i \le B$ for some $i$. Let $v$ be the largest reward among the
options with $c_i \le B$. For a real weight $W$, the penalized reward of $i$ is
$p_W(i) = r_i - W\max(0, c_i - B)$, and $W_0$ is the largest of $0$ and of the ratios
$(r_i - v)/(c_i - B)$ over the options with $c_i > B$. Let $W > W_0$ and let $\eta$ be a real
number. Then every option $i$ with $p_W(i) \ge v - \eta$ has:

1. $\max(0, c_i - B) \le \eta/(W - W_0)$;
2. $r_i \ge v - \eta$.

Source: derived here. Background: W. I. Zangwill, *Non-linear programming via penalty functions*,
Management Science 13 (1967), 344–358 (not read; unverified). -/
theorem nearly_best_options [Fintype ι] [Nonempty ι] {c r : ι → ℝ} {B v W η : ℝ} {i : ι}
    (hv : IsGreatest {x | ∃ i, c i ≤ B ∧ r i = x} v) (hW : threshold c r B v < W)
    (hi : v - η ≤ penalized c r B W i) :
    max 0 (c i - B) ≤ η / (W - threshold c r B v) ∧ v - η ≤ r i := by
  have h0 : 0 ≤ threshold c r B v := le_max_left _ _
  have hW0 : 0 < W - threshold c r B v := by linarith
  have hpen : penalized c r B W i ≤ r i := by
    unfold penalized
    have : 0 ≤ W * max 0 (c i - B) := mul_nonneg (by linarith) (le_max_left _ _)
    linarith
  refine ⟨?_, hi.trans hpen⟩
  by_cases hc : B < c i
  · have hr := ratio_le_threshold c r B v i
    rw [ite_eq_left hc, div_le_iff₀ (by linarith)] at hr
    unfold penalized at hi
    rw [max_eq_right (by linarith)] at hi ⊢
    rw [le_div_iff₀ hW0]
    nlinarith
  · push Not at hc
    have := penalized_le hv hW.le i
    rw [max_eq_left (by linarith)]
    exact div_nonneg (by linarith) hW0.le

-- With cost `x ≥ 0`, reward `√x` and budget `0`, the penalized reward is `√x - W x`.
private theorem penalized_sqrt (W : ℝ) (x : ℝ≥0) :
    penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 W x = √(x : ℝ) - W * x := by
  simp [penalized]

-- `√x - W x ≤ 1 / (4 W)`, with equality exactly at `x = 1 / (4 W²)`, for `W > 0`.
private theorem sqrt_sub_mul_le {W : ℝ} (hW : 0 < W) (x : ℝ≥0) :
    √(x : ℝ) - W * x ≤ 1 / (4 * W) ∧
      (√(x : ℝ) - W * x = 1 / (4 * W) ↔ (x : ℝ) = 1 / (4 * W ^ 2)) := by
  set t := √(x : ℝ) with ht
  have hx : (x : ℝ) = t ^ 2 := (Real.sq_sqrt x.2).symm
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hid : 1 / (4 * W) - (t - W * x) = W * (t - 1 / (2 * W)) ^ 2 := by
    rw [hx]
    field_simp
    ring
  refine ⟨by nlinarith [sq_nonneg (t - 1 / (2 * W))], ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h2 : W * (t - 1 / (2 * W)) ^ 2 = 0 := by linarith
    have h3 : t = 1 / (2 * W) := by
      have := (mul_eq_zero.1 h2).resolve_left hW.ne'
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linarith
    rw [hx, h3]
    field_simp
    ring
  · have h3 : t = 1 / (2 * W) := by
      rw [ht, h, show (1 : ℝ) / (4 * W ^ 2) = (1 / (2 * W)) ^ 2 by field_simp; ring]
      exact Real.sqrt_sq (by positivity)
    have : W * (t - 1 / (2 * W)) ^ 2 = 0 := by rw [h3]; ring
    linarith

/-- **For the options $x \ge 0$ with the cost $x$, the reward $\sqrt x$ and the budget $0$, every
option with the largest penalized reward $\sqrt x - Wx$ for a weight $W \ge 0$ is over the budget;
for $W > 0$ the only such option has the cost $1/(4W^2)$, every penalized reward is at most
$1/(4W)$, and $1/(4W^2) \to 0$ as $W \to \infty$.** For every real number $x \ge 0$ let the option
$x$ have the cost $x$ and the reward $\sqrt x$, let the budget be $0$, so that only the option $0$
is within it, and for a real weight $W$ let $p_W(x) = \sqrt x - W\max(0, x - 0) = \sqrt x - Wx$.
Then:

1. for every $W \ge 0$, every $x \ge 0$ with $p_W(y) \le p_W(x)$ for every $y \ge 0$ has $x > 0$;
2. for every $W > 0$ and every $x \ge 0$: $p_W(y) \le p_W(x)$ for every $y \ge 0$ exactly when
   $x = 1/(4W^2)$, and $p_W(x) \le 1/(4W)$;
3. $1/(4W^2) \to 0$ as $W \to \infty$.

Source: derived here. -/
theorem infinitely_many_options :
    (∀ W : ℝ, 0 ≤ W → ∀ x : ℝ≥0,
      (∀ y : ℝ≥0, penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 W y ≤
        penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 W x) → 0 < (x : ℝ)) ∧
    (∀ W : ℝ, 0 < W → ∀ x : ℝ≥0,
      ((∀ y : ℝ≥0, penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 W y ≤
        penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 W x) ↔
        (x : ℝ) = 1 / (4 * W ^ 2)) ∧
      penalized (fun y : ℝ≥0 => (y : ℝ)) (fun y => √(y : ℝ)) 0 W x ≤ 1 / (4 * W)) ∧
    Tendsto (fun W : ℝ => 1 / (4 * W ^ 2)) atTop (𝓝 0) := by
  refine ⟨fun W hW x hx => ?_, fun W hW x => ⟨⟨fun h => ?_, fun h y => ?_⟩, ?_⟩, ?_⟩
  · -- the option `t²` with `t = 1 / (2 (W + 1))` beats the option of cost `0`
    by_contra h0
    push Not at h0
    have hx0 : (x : ℝ) = 0 := le_antisymm h0 x.2
    set t : ℝ := 1 / (2 * (W + 1)) with htdef
    have ht : 0 < t := by positivity
    have hy := hx (Real.toNNReal (t ^ 2))
    rw [penalized_sqrt, penalized_sqrt, hx0, Real.sqrt_zero, mul_zero, sub_zero,
      Real.coe_toNNReal _ (by positivity), Real.sqrt_sq ht.le] at hy
    have hWt : W * t < 1 := by
      rw [htdef, mul_one_div, div_lt_one (by positivity)]
      linarith
    nlinarith
  · have hbest : (1 : ℝ) / (4 * W ^ 2) ≥ 0 := by positivity
    have hy := h (Real.toNNReal (1 / (4 * W ^ 2)))
    rw [penalized_sqrt, penalized_sqrt] at hy
    have hval := (sqrt_sub_mul_le hW (Real.toNNReal (1 / (4 * W ^ 2)))).2.2
      (Real.coe_toNNReal _ hbest)
    exact (sqrt_sub_mul_le hW x).2.1 (le_antisymm (sqrt_sub_mul_le hW x).1 (hval ▸ hy))
  · rw [penalized_sqrt, penalized_sqrt, ((sqrt_sub_mul_le hW x).2).2 h]
    exact (sqrt_sub_mul_le hW y).1
  · rw [penalized_sqrt]
    exact (sqrt_sub_mul_le hW x).1
  · have h4 : Tendsto (fun W : ℝ => 4 * W ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop h4

/-- **For a random cost $T$ with a finite mean on a probability space and a real budget $B$, the
excess of the mean cost is at most the mean of the excess, $\max(0, E T - B) \le E\max(0, T - B)$;
for the budget $200$, an option with the cost $0$ or $400$ with probability $1/2$ each and the
reward $4/5$, and an option with the sure cost $200$ and the reward $11/20$, the penalty on the
excess of the mean cost gives the first option the larger penalized reward for every real weight,
and the penalty on the mean of the excess gives the second one the larger penalized reward exactly
when the weight is above $1/400$.** On a probability space, let $T$ be a real random cost with a
finite mean $E T$ and let $B$ be a real number. Let $T'$ take the values $0$ and $400$ with
probability $1/2$ each. Then:

1. $\max(0, E T - B) \le E\max(0, T - B)$;
2. $11/20 - W\max(0, 200 - 200) < 4/5 - W\max(0, E T' - 200)$ for every real $W$;
3. $4/5 - W E\max(0, T' - 200) < 11/20 - W\max(0, 200 - 200)$ exactly when $W > 1/400$.

Source: derived here. -/
theorem excess_of_the_mean_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ} (hT : Integrable T μ) (B : ℝ) :
    max 0 (μ[T] - B) ≤ μ[fun ω => max 0 (T ω - B)] ∧
    (∀ W : ℝ, (11 / 20 : ℝ) - W * max 0 (200 - 200) <
      4 / 5 - W *
        max 0 (∫ b, (if b then (400 : ℝ) else 0) ∂(uniformOn (Set.univ : Set Bool)) - 200)) ∧
    (∀ W : ℝ, (4 / 5 : ℝ) - W * ∫ b, max 0 ((if b then (400 : ℝ) else 0) - 200)
        ∂(uniformOn (Set.univ : Set Bool)) < 11 / 20 - W * max 0 (200 - 200) ↔ 1 / 400 < W) := by
  have hint : ∀ f : Bool → ℝ,
      ∫ b, f b ∂(uniformOn (Set.univ : Set Bool)) = (f true + f false) / 2 := fun f => by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, measureReal_def,
        measureReal_def, uniformOn_univ, uniformOn_univ]
      simp
      ring
  refine ⟨?_, fun W => ?_, fun W => ?_⟩
  · refine max_le (integral_nonneg fun ω => le_max_left _ _) ?_
    have h1 : Integrable (fun ω => max 0 (T ω - B)) μ :=
      ((integrable_const 0).sup (hT.sub (integrable_const B)))
    calc μ[T] - B = ∫ ω, (T ω - B) ∂μ := by
          rw [integral_sub hT (integrable_const B), integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (hT.sub (integrable_const B)) h1 fun ω => le_max_right _ _
  · rw [hint]
    norm_num
  · rw [hint]
    norm_num
    constructor <;> intro h <;> linarith

end MathlibExt.Analysis.Optimization.PenaltyOnExcess
