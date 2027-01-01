/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy

/-!
# The ranking accuracy of the KL-regularized optimal policy never rises with the regularization

Fine-tuning with a reward $r$ and a penalty $\beta$ times the relative entropy to a reference law
$\pi_{\mathrm{ref}}$ ideally gives the policy
$\pi^*(y) \propto \pi_{\mathrm{ref}}(y) e^{r(y)/\beta}$. For a reference law positive at every
answer and $\beta > 0$, this policy ranks $y$ above $y'$ exactly when
$r(y) - r(y') > \beta \log(\pi_{\mathrm{ref}}(y')/\pi_{\mathrm{ref}}(y))$, so it can rank a pair
against the reward when the reference prefers the worse answer strongly enough. Its ranking
accuracy, over the ordered pairs with $r(y) > r(y')$, so that each pair of answers with different
rewards counts once, never rises as $\beta$ grows. When two answers have different rewards, it
tends to $1$ as $\beta \to 0$ and, as
$\beta \to \infty$, to the share of these pairs that the reference does not rank the other way;
answers of equal reference weight are ranked by the reward for every $\beta > 0$.

* `rewardPairs`, `correctPairs`, `accuracy`: the ordered pairs with $r(y) > r(y')$, those the
  optimal policy ranks in the same order, and the share of these.
* `optimalPolicy_lt_iff`: the criterion for one pair.
* `antitoneOn_accuracy`: the accuracy never rises with $\beta$.
* `eventually_correctPairs_zero`, `eventually_correctPairs_atTop`, `tendsto_accuracy`: the pairs
  ranked as the rewards rank them for small and for large $\beta$, and the two limits of the
  accuracy.

**Reading.** If the reference gives the worse answer six times the weight of the better one and the
rewards differ by $2$, the optimal policy ranks the pair by the reward at $\beta = 1$ and against it
at $\beta = 2$ (tests).

## References

* A. Chen, S. Malladi, L. H. Zhang, X. Chen, Q. Zhang, R. Ranganath and K. Cho, *Preference Learning
  Algorithms Do Not Learn Preference Rankings*, NeurIPS, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.RankingAccuracy

open Finset Filter Topology Cslib.MachineLearning.KLRegularizedReward

variable {X Y : Type*} [Fintype Y]

/-- **The ordered pairs ranked by the reward.** For rewards $r$ on prompts and a finite set of
answers, and a prompt $x$, the ordered pairs $(y, y')$ of answers with $r(x, y) > r(x, y')$; each
pair of answers with different rewards appears once, and pairs of equal reward do not appear.

Source: introduced here, as notation. -/
noncomputable def rewardPairs (r : X × Y → ℝ) (x : X) : Finset (Y × Y) :=
  univ.filter fun q => r (x, q.2) < r (x, q.1)

/-- **The pairs the optimal policy ranks as the reward does.** For rewards $r$, a reference policy
$\pi_{\mathrm{ref}}$, a real $\beta$ and a prompt $x$, the ordered pairs $(y, y')$ with
$r(x, y) > r(x, y')$ to which the KL-regularized optimal policy $\pi^*$ gives
$\pi^*(y') < \pi^*(y)$.

Source: introduced here, as notation. -/
noncomputable def correctPairs (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) :
    Finset (Y × Y) :=
  (rewardPairs r x).filter fun q =>
    (optimalPolicy r πref β x q.2).toReal < (optimalPolicy r πref β x q.1).toReal

/-- **The ranking accuracy of the optimal policy.** The number of ordered pairs with
$r(x, y) > r(x, y')$ that the KL-regularized optimal policy ranks in the same order, divided by the
number of these pairs; it is $0$ by Lean's convention $0/0 = 0$ when all answers have the same
reward.

Source: introduced here, as notation, for the ranking accuracy of A. Chen, S. Malladi, L. H. Zhang,
X. Chen, Q. Zhang, R. Ranganath and K. Cho, *Preference Learning Algorithms Do Not Learn Preference
Rankings*, NeurIPS, 2024, in substance. -/
noncomputable def accuracy (r : X × Y → ℝ) (πref : X → PMF Y) (β : ℝ) (x : X) : ℝ :=
  (correctPairs r πref β x).card / (rewardPairs r x).card

/-- **For a reference law positive at the two answers and $\beta > 0$, the optimal policy ranks $y$
above $y'$ exactly when $r(y) - r(y') > \beta \log(\pi_{\mathrm{ref}}(y')/\pi_{\mathrm{ref}}(y))$.**
For rewards $r$, a reference policy with $\pi_{\mathrm{ref}}(y \mid x) > 0$ and
$\pi_{\mathrm{ref}}(y' \mid x) > 0$, and $\beta > 0$, the KL-regularized optimal policy gives
$\pi^*(y' \mid x) < \pi^*(y \mid x)$ if and only if
$\beta \log(\pi_{\mathrm{ref}}(y' \mid x)/\pi_{\mathrm{ref}}(y \mid x)) < r(x, y) - r(x, y')$.

Source: A. Chen, S. Malladi, L. H. Zhang, X. Chen, Q. Zhang, R. Ranganath and K. Cho, *Preference
Learning Algorithms Do Not Learn Preference Rankings*, NeurIPS, 2024, in substance. -/
theorem optimalPolicy_lt_iff (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β) (x : X)
    {y y' : Y} (hy : 0 < (πref x y).toReal) (hy' : 0 < (πref x y').toReal) :
    (optimalPolicy r πref β x y').toReal < (optimalPolicy r πref β x y).toReal ↔
      β * Real.log ((πref x y').toReal / (πref x y).toReal) < r (x, y) - r (x, y') := by
  rw [optimalPolicy_toReal, optimalPolicy_toReal,
    div_lt_div_iff_of_pos_right (partitionFunction_pos r πref β x),
    ← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul hy'.ne' (Real.exp_pos _).ne',
    Real.log_mul hy.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
    Real.log_div hy'.ne' hy.ne', ← lt_div_iff₀' hβ, sub_div]
  constructor <;> intro h <;> linarith


-- membership in the pairs ranked as the rewards rank them, for `β > 0`
private theorem mem_correctPairs_iff (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : 0 < β)
    (x : X) (hpos : ∀ y, 0 < (πref x y).toReal) (q : Y × Y) :
    q ∈ correctPairs r πref β x ↔ q ∈ rewardPairs r x ∧
      β * Real.log ((πref x q.2).toReal / (πref x q.1).toReal) < r (x, q.1) - r (x, q.2) := by
  rw [correctPairs, mem_filter, optimalPolicy_lt_iff r πref hβ x (hpos _) (hpos _)]

/-- **For a reference law positive at every answer, the ranking accuracy never rises as $\beta > 0$
grows.** For rewards $r$, a prompt $x$ and a reference policy positive at every answer,
the ranking accuracy is nonincreasing in $\beta$ on $\beta > 0$: every pair ranked as the reward
ranks it at some $\beta$ is so ranked at every smaller $\beta > 0$.

Source: derived here. -/
theorem antitoneOn_accuracy (r : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hpos : ∀ y, 0 < (πref x y).toReal) :
    AntitoneOn (fun β => accuracy r πref β x) (Set.Ioi 0) := by
  intro β₁ hβ₁ β₂ hβ₂ h12
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.2 (card_le_card fun q hq => ?_)
  rw [mem_correctPairs_iff r πref hβ₂ x hpos] at hq
  rw [mem_correctPairs_iff r πref hβ₁ x hpos]
  refine ⟨hq.1, ?_⟩
  have hr : 0 < r (x, q.1) - r (x, q.2) := by
    have := (mem_filter.1 hq.1).2; linarith
  set L := Real.log ((πref x q.2).toReal / (πref x q.1).toReal)
  rcases le_or_gt L 0 with hL | hL
  · nlinarith [Set.mem_Ioi.1 hβ₁]
  · nlinarith

/-- **For a reference law positive at every answer and $\beta > 0$ small enough, the optimal policy
ranks every pair as the reward does.** For rewards $r$, a prompt $x$ and a reference policy positive
at every answer, for all $\beta > 0$ close enough to $0$, every ordered pair with
$r(x, y) > r(x, y')$ has $\pi^*(y') < \pi^*(y)$.

Source: derived here. -/
theorem eventually_correctPairs_zero (r : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hpos : ∀ y, 0 < (πref x y).toReal) :
    ∀ᶠ β in 𝓝[>] 0, correctPairs r πref β x = rewardPairs r x := by
  have h : ∀ q ∈ rewardPairs r x, ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < β ∧
      β * Real.log ((πref x q.2).toReal / (πref x q.1).toReal) < r (x, q.1) - r (x, q.2) := by
    intro q hq
    have hr : 0 < r (x, q.1) - r (x, q.2) := by
      have := (mem_filter.1 hq).2; linarith
    have ht : Tendsto (fun β : ℝ => β * Real.log ((πref x q.2).toReal / (πref x q.1).toReal))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun β : ℝ => β * Real.log ((πref x q.2).toReal / (πref x q.1).toReal))
          (𝓝 0) (𝓝 (0 * Real.log ((πref x q.2).toReal / (πref x q.1).toReal))) :=
        tendsto_id.mul_const _
      rw [zero_mul] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    exact (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and (ht.eventually (gt_mem_nhds hr))
  filter_upwards [(eventually_all_finset _).2 h] with β hβ
  refine filter_true_of_mem fun q hq => ?_
  rw [optimalPolicy_lt_iff r πref (hβ q hq).1 x (hpos _) (hpos _)]
  exact (hβ q hq).2

/-- **For a reference law positive at every answer and $\beta$ large enough, the optimal policy
ranks as the reward does exactly the pairs that the reference does not rank the other way.** For
rewards $r$, a prompt $x$ and a reference policy positive at every answer, for all $\beta$ large
enough, an ordered pair with $r(x, y) > r(x, y')$ has $\pi^*(y') < \pi^*(y)$ if and only if
$\pi_{\mathrm{ref}}(y') \le \pi_{\mathrm{ref}}(y)$; answers of equal reference weight are ranked by
the reward.

Source: derived here. -/
theorem eventually_correctPairs_atTop (r : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hpos : ∀ y, 0 < (πref x y).toReal) :
    ∀ᶠ β in atTop, correctPairs r πref β x =
      (rewardPairs r x).filter fun q => (πref x q.2).toReal ≤ (πref x q.1).toReal := by
  have h : ∀ q ∈ rewardPairs r x, ∀ᶠ β in atTop, 0 < β ∧
      (β * Real.log ((πref x q.2).toReal / (πref x q.1).toReal) < r (x, q.1) - r (x, q.2) ↔
        (πref x q.2).toReal ≤ (πref x q.1).toReal) := by
    intro q hq
    have hr : 0 < r (x, q.1) - r (x, q.2) := by
      have := (mem_filter.1 hq).2; linarith
    set L := Real.log ((πref x q.2).toReal / (πref x q.1).toReal) with hLdef
    have hLiff : L ≤ 0 ↔ (πref x q.2).toReal ≤ (πref x q.1).toReal := by
      rw [hLdef, Real.log_nonpos_iff (div_pos (hpos _) (hpos _)).le, div_le_one (hpos _)]
    filter_upwards [eventually_gt_atTop (max 0 ((r (x, q.1) - r (x, q.2)) / L))] with β hβ
    have hβ0 : 0 < β := lt_of_le_of_lt (le_max_left _ _) hβ
    refine ⟨hβ0, ?_⟩
    rw [← hLiff]
    rcases le_or_gt L 0 with hL | hL
    · exact ⟨fun _ => hL, fun _ => by nlinarith⟩
    · have : (r (x, q.1) - r (x, q.2)) / L < β := lt_of_le_of_lt (le_max_right _ _) hβ
      rw [div_lt_iff₀ hL] at this
      exact ⟨fun h => absurd h (by linarith), fun h => absurd h (not_le.2 hL)⟩
  filter_upwards [(eventually_all_finset _).2 h] with β hβ
  refine filter_congr fun q hq => ?_
  rw [optimalPolicy_lt_iff r πref (hβ q hq).1 x (hpos _) (hpos _)]
  exact (hβ q hq).2

/-- **For a reference law positive at every answer and two answers of different rewards, the ranking
accuracy tends to $1$ as $\beta \to 0$ and to the share of the pairs that the reference does not
rank the other way as $\beta \to \infty$.** For rewards $r$, a prompt $x$ with two answers of
different rewards and a reference policy positive at every answer, the ranking accuracy tends to $1$
as $\beta \to 0^+$, and to the number of ordered pairs with $r(x, y) > r(x, y')$ and
$\pi_{\mathrm{ref}}(y') \le \pi_{\mathrm{ref}}(y)$ divided by the number of ordered pairs with
$r(x, y) > r(x, y')$ as $\beta \to \infty$.

Source: derived here. -/
theorem tendsto_accuracy (r : X × Y → ℝ) (πref : X → PMF Y) (x : X)
    (hpos : ∀ y, 0 < (πref x y).toReal) (hne : (rewardPairs r x).Nonempty) :
    Tendsto (fun β => accuracy r πref β x) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun β => accuracy r πref β x) atTop
      (𝓝 ((((rewardPairs r x).filter fun q =>
        (πref x q.2).toReal ≤ (πref x q.1).toReal).card : ℝ) / (rewardPairs r x).card)) := by
  have hc : ((rewardPairs r x).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 hne).ne'
  refine ⟨?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_correctPairs_zero r πref x hpos] with β hβ
    rw [accuracy, hβ, div_self hc]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_correctPairs_atTop r πref x hpos] with β hβ
    rw [accuracy, hβ]

end Cslib.MachineLearning.RankingAccuracy
