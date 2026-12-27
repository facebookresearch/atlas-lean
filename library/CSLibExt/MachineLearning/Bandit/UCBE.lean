/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.UniformRecommendation

/-!
# UCB-E

UCB-E is a policy for best-arm identification with a fixed budget of rounds. With a real
parameter $a$, after a history in which arm $i$ has been pulled $T_i \ge 1$ times with mean reward
$\hat X_i$, its index is $B_i = \hat X_i + \sqrt{a / T_i}$, and an arm never pulled has the index
$+\infty$. In every round UCB-E pulls an arm of largest index, and after the last round it
recommends an arm of largest mean reward.

This file states these two rules for a policy and a recommendation rule, with any choice among
tied arms, random or not, for the pulls. Choosing the least arm among the tied ones satisfies
them; the policy so obtained is the policy UCB$(\delta)$ of this library for $\delta = e^{-a/2}$,
whose index is the one above. Under the law of the rounds of a policy that follows the first
rule, on any stochastic bandit with $k$ arms, almost surely every pull is an arm of largest index,
and the first $k$ pulls meet each arm once; so after $n \ge k$ rounds every arm has been pulled
and every mean compared by the recommendation rule is a mean of observed rewards.

## References

* [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
  (Section 2, p. 2, and Section 3, Figure 2, p. 4)][audibert2010best]
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-! ### The index -/

/- With `δ = e^{-a/2}`, the exploration bonus `√(2 log (1/δ) / s)` of UCB(δ) is `√(a / s)`, for
every real `a`. -/
theorem bonus_exp_neg_half (a : ℝ) (s : ℕ) : UCB.bonus (Real.exp (-(a / 2))) s = √(a / s) := by
  rw [UCB.bonus, one_div, ← Real.exp_neg, neg_neg, Real.log_exp, show 2 * (a / 2) = a by ring]

/- The UCB-E index of arm `i` after the history `h`: `+∞` before the first pull of `i`, and
afterwards the mean of its rewards plus `√(a / T_i)`, where `T_i` is its number of pulls. It is
the UCB(δ) index for `δ = e^{-a/2}`. -/
theorem ucbIndex_exp_neg_half (a : ℝ) {t : ℕ} (h : History k t) (i : Fin k) :
    UCB.ucbIndex (Real.exp (-(a / 2))) h i =
      if pullCount i h = 0 then ⊤
      else ((UCB.rewardSum i h / pullCount i h + √(a / pullCount i h) : ℝ) : EReal) := by
  rw [UCB.ucbIndex, bonus_exp_neg_half]

/- For UCB(δ) with any real `δ`, so for UCB-E: if some arm has not been pulled in `h`, no arm of
largest index after `h` has been pulled in `h`, since an arm never pulled has the index `+∞` and a
pulled arm a real index. -/
theorem pullCount_eq_zero_of_isMaxOn_ucbIndex {δ : ℝ} {t : ℕ} {h : History k t} {i j : Fin k}
    (hj : pullCount j h = 0) (hi : IsMaxOn (UCB.ucbIndex δ h) Set.univ i) : pullCount i h = 0 := by
  by_contra hne
  have hle := isMaxOn_univ_iff.1 hi j
  rw [UCB.ucbIndex, ite_eq_left hj, UCB.ucbIndex, ite_eq_right hne] at hle
  exact EReal.coe_ne_top _ (top_le_iff.1 hle)

private theorem measurableSet_isMaxOn_ucbIndex (δ : ℝ) (t : ℕ) :
    MeasurableSet {p : History k t × Fin k | IsMaxOn (UCB.ucbIndex δ p.1) Set.univ p.2} := by
  simp_rw [isMaxOn_univ_iff]
  refine measurableSet_setOfPred.2 (measurable_from_prod_countable_left fun i ↦ ?_)
  exact Measurable.forall fun j ↦ measurableSet_setOfPred.1
    (measurableSet_le (UCB.measurable_ucbIndex δ j) (UCB.measurable_ucbIndex δ i))

/-! ### The rules of UCB-E -/

/-- **UCB-E.** Let $k$ be a number of arms and let $a$ be a real number. For a history $h$ and an
arm $i$, let $T_i(h)$ be the number of rounds of $h$ in which arm $i$ is pulled, let
$\hat X_i(h)$ be the mean of the rewards of these rounds when $T_i(h) \ge 1$, and let
$\hat X_i(h) = 0$ when $T_i(h) = 0$. The index of arm $i$ after $h$ is

$$
B_i(h) = \hat X_i(h) + \sqrt{\frac{a}{T_i(h)}} \quad \text{if } T_i(h) \ge 1, \qquad
B_i(h) = +\infty \quad \text{if } T_i(h) = 0,
$$

where the square root of a negative number is $0$. A policy $\pi$ and a recommendation rule $J$,
which gives an arm $J(h)$ for every history $h$, follow UCB-E for the parameter $a$ when:

1. for every $t \ge 0$ and every history $h$ of $t$ rounds, the law $\pi_{t+1}(\cdot \mid h)$ of
   the arm pulled in round $t + 1$ gives probability $1$ to the set of arms $i$ at which $B_i(h)$
   is largest;
2. for every $n \ge 0$ and every history $h$ of $n$ rounds, $\hat X_i(h)$ is largest at the arm
   $i = J(h)$.

Any rule among tied arms is allowed, and the pull may choose among them at random.

Source: [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
(Section 2, p. 2, and Section 3, Figure 2, p. 4)][audibert2010best]. The source takes $a > 0$,
rewards in $[0, 1]$ and a given number $n$ of rounds, writes $B_{i,s}$ for the index of an arm
pulled $s$ times, and fixes no rule among tied arms. Here $a$ is any real number, rewards are any
real numbers, both rules apply after every history, the recommendation is a function of the
history with any arm of largest empirical mean allowed, and the empirical mean used by the
recommendation rule is $0$ for an arm never pulled. -/
structure IsUCBE (a : ℝ) (π : Policy k) (J : (n : ℕ) → History k n → Fin k) : Prop where
  /-- After every history, the policy pulls an arm of largest index almost surely. -/
  ae_isMaxOn_kernel (t : ℕ) (h : History k t) :
    ∀ᵐ i ∂π.kernel t h, IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) h) Set.univ i
  /-- After every history, the recommended arm has the largest mean reward. -/
  isMaxOn_recommendation (n : ℕ) (h : History k n) :
    IsMaxOn (fun i ↦ UCB.rewardSum i h / pullCount i h) Set.univ (J n h)

/-! ### Least-index ties -/

private theorem argmax_finRange_eq_some [NeZero k] {α : Type*} [LinearOrder α] (f : Fin k → α) :
    (List.finRange k).argmax f = some (((List.finRange k).argmax f).getD 0) := by
  obtain ⟨m, hm⟩ : ∃ m, (List.finRange k).argmax f = some m :=
    Option.ne_none_iff_exists'.mp fun h ↦ by
      rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h
      exact NeZero.ne k h
  rw [hm, Option.getD_some]

private theorem isMaxOn_argmax_finRange [NeZero k] {α : Type*} [LinearOrder α] (f : Fin k → α) :
    IsMaxOn f Set.univ (((List.finRange k).argmax f).getD 0) :=
  isMaxOn_univ_iff.2 fun i ↦
    List.le_of_mem_argmax (List.mem_finRange i) (argmax_finRange_eq_some f)

private theorem argmax_finRange_le [NeZero k] {α : Type*} [LinearOrder α] (f : Fin k → α)
    {i : Fin k} (hi : IsMaxOn f Set.univ i) : ((List.finRange k).argmax f).getD 0 ≤ i := by
  have h := (List.argmax_eq_some_iff.1 (argmax_finRange_eq_some f)).2.2 i (List.mem_finRange i)
    (isMaxOn_univ_iff.1 hi _)
  rwa [List.idxOf_finRange, List.idxOf_finRange] at h

/- For `k ≥ 1` arms and any real `δ`, the arm chosen by UCB(δ) is at most every arm of largest
index: it is the least such arm. -/
theorem ucbArm_le_of_isMaxOn [NeZero k] {δ : ℝ} {t : ℕ} {h : History k t} {i : Fin k}
    (hi : IsMaxOn (UCB.ucbIndex δ h) Set.univ i) : UCB.ucbArm δ h ≤ i := by
  rw [UCB.ucbArm_eq]
  exact argmax_finRange_le _ hi

/- For `k ≥ 1` arms, the empirical recommendation is at most every arm of largest mean reward, an
arm never pulled counting `0`: it is the least such arm. -/
theorem historyRecommendation_le_of_isMaxOn [NeZero k] {n : ℕ} {h : History k n} {i : Fin k}
    (hi : IsMaxOn (fun j ↦ UCB.rewardSum j h / pullCount j h) Set.univ i) :
    historyRecommendation n h ≤ i :=
  argmax_finRange_le _ hi

/-- **UCB-E with least-index ties.** Let $k \ge 1$ be a number of arms, numbered $1, \dots, k$,
and let $a$ be a real number. For a history $h$ and an arm $i$, let $T_i(h)$ be the number of
rounds of $h$ in which arm $i$ is pulled, let $\hat X_i(h)$ be the mean of the rewards of these
rounds, with $\hat X_i(h) = 0$ when $T_i(h) = 0$, and let the index be $B_i(h) = +\infty$ when
$T_i(h) = 0$ and $B_i(h) = \hat X_i(h) + \sqrt{a / T_i(h)}$ otherwise, where $\sqrt{x} = 0$ for
$x < 0$. Consider the policy that, after every history $h$ of $t \ge 0$ rounds, pulls in round
$t + 1$ the least arm $i$ at which $B_i(h)$ is largest, and the recommendation rule that gives,
after every history $h$, the least arm $i$ at which $\hat X_i(h)$ is largest. They follow UCB-E
for the parameter $a$: after every history $h$ of $t$ rounds, the law of the arm pulled in round
$t + 1$ gives probability $1$ to the arms at which $B_i(h)$ is largest, and the recommended arm is
an arm at which $\hat X_i(h)$ is largest.

Source: [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
(Section 3, Figure 2, p. 4)][audibert2010best]. The source takes $a > 0$ and rewards in $[0, 1]$,
and fixes no rule among tied arms; here $a$ is any real number, the rewards are any real numbers,
and the least arm is one choice among tied arms. -/
theorem isUCBE_ucb [NeZero k] (a : ℝ) :
    IsUCBE a (UCB.ucb (k := k) (Real.exp (-(a / 2)))) historyRecommendation where
  ae_isMaxOn_kernel t h := by
    rw [UCB.ucb_kernel, Kernel.deterministic_apply, ae_dirac_eq]
    exact Filter.eventually_pure.2 (isMaxOn_univ_iff.2 (UCB.ucbIndex_le_ucbArm _ h))
  isMaxOn_recommendation _ _ := isMaxOn_argmax_finRange _

variable {a : ℝ} {π : Policy k} {J : (n : ℕ) → History k n → Fin k}

/- For a policy whose kernels are the point masses at `f t h`, the sampling rule of UCB-E says that
`f t h` is an arm of largest index after every history `h`. -/
theorem IsUCBE.isMaxOn_of_kernel_eq_deterministic (hπ : IsUCBE a π J)
    {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t))
    (hπf : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t)) (t : ℕ) (h : History k t) :
    IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) h) Set.univ (f t h) := by
  have hmax := hπ.ae_isMaxOn_kernel t h
  rw [hπf, Kernel.deterministic_apply, ae_dirac_eq] at hmax
  exact Filter.eventually_pure.1 hmax

/-! ### UCB-E in the canonical bandit model -/

/-- **UCB-E pulls arms of largest index.** Let $\nu$ be a stochastic bandit with $k$ arms, whose
reward laws are any probability measures on $\mathbb{R}$, and let $a$ be a real number. For a
history $h$ and an arm $i$, let $T_i(h)$ be the number of rounds of $h$ in which arm $i$ is pulled,
let $\hat X_i(h)$ be the mean of the rewards of these rounds, with $\hat X_i(h) = 0$ when
$T_i(h) = 0$, and let the index be $B_i(h) = +\infty$ when $T_i(h) = 0$ and
$B_i(h) = \hat X_i(h) + \sqrt{a / T_i(h)}$ otherwise, where $\sqrt{x} = 0$ for $x < 0$. Let a
policy $\pi$ and a recommendation rule $J$ follow UCB-E for the parameter $a$, with any rule among
tied arms: after every history $h$ of $t \ge 0$ rounds, the law $\pi_{t+1}(\cdot \mid h)$ of the
arm pulled in round $t + 1$ gives probability $1$ to the arms $i$ at which $B_i(h)$ is largest,
and $\hat X_i(h)$ is largest at the arm $i = J(h)$. Let $(A_1, X_1, \dots, A_n, X_n)$ be the
history of $n$ rounds of $\pi$ on $\nu$, with $A_u$ the arm pulled and $X_u$ the reward received
in round $u$. Then for every round $u \in \{1, \dots, n\}$, almost surely $B_i(h_{u-1})$ is
largest at the arm $i = A_u$, where $h_{u-1} = (A_1, X_1, \dots, A_{u-1}, X_{u-1})$ is the history
of the first $u - 1$ rounds.

Source: [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
(Section 3, Figure 2, p. 4)][audibert2010best]. The source states the pull rule for $a > 0$ and
rewards in $[0, 1]$, as the definition of the algorithm; here $a$ is any real number and the
reward laws are any probability measures on $\mathbb{R}$. -/
theorem IsUCBE.ae_isMaxOn_canonicalLaw (hπ : IsUCBE a π J) (ν : StochasticBandit k) {n : ℕ}
    (u : Fin n) :
    ∀ᵐ h ∂canonicalLaw ν π n,
      IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) (Fin.take u u.isLt.le h)) Set.univ (h u).1 := by
  have hc : ∀ᵐ p ∂(canonicalLaw ν π u ⊗ₘ π.kernel u),
      IsMaxOn (UCB.ucbIndex (Real.exp (-(a / 2))) p.1) Set.univ p.2 :=
    Measure.ae_compProd_of_ae_ae (measurableSet_isMaxOn_ucbIndex _ _)
      (Filter.Eventually.of_forall fun g ↦ hπ.ae_isMaxOn_kernel u g)
  rw [← map_take_action_canonicalLaw ν π u] at hc
  exact ae_of_ae_map (History.measurable_take_action u).aemeasurable hc

/- A history of fewer than `k` rounds leaves some arm unpulled. -/
private theorem exists_pullCount_eq_zero {t : ℕ} (ht : t < k) (h : History k t) :
    ∃ j, pullCount j h = 0 := by
  by_contra hcon
  push Not at hcon
  have hk : ∑ _j : Fin k, 1 ≤ ∑ j, pullCount j h :=
    sum_le_sum fun j _ ↦ Nat.one_le_iff_ne_zero.2 (hcon j)
  rw [sum_pullCount, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hk
  omega

/- In a history of `k` rounds in which every round pulls an arm of largest index after the
earlier rounds, every arm is pulled exactly once. -/
private theorem pullCount_eq_one_of_isMaxOn_ucbIndex {δ : ℝ} {h : History k k}
    (hmax : ∀ u : Fin k, IsMaxOn (UCB.ucbIndex δ (Fin.take u u.isLt.le h)) Set.univ (h u).1)
    (i : Fin k) : pullCount i h = 1 := by
  -- the arm of round `v + 1` was not pulled in an earlier round `u + 1`
  have hfresh : ∀ u v : Fin k, u < v → (h u).1 ≠ (h v).1 := by
    intro u v huv heq
    obtain ⟨j, hj⟩ := exists_pullCount_eq_zero v.isLt (Fin.take v v.isLt.le h)
    have h0 := pullCount_eq_zero_of_isMaxOn_ucbIndex hj (hmax v)
    have hpos : 0 < pullCount (h v).1 (Fin.take v v.isLt.le h) := by
      refine card_pos.2 ⟨⟨u, huv⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [Fin.take_apply, ← heq]
      rfl
    omega
  have hinj : Function.Injective fun u ↦ (h u).1 := by
    intro u v huv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hfresh u v hlt huv
    · exact hfresh v u hlt huv.symm
  obtain ⟨w, hw⟩ := (Finite.injective_iff_bijective.1 hinj).2 i
  refine le_antisymm (card_le_one.2 fun u hu v hv ↦ hinj ?_)
    (card_pos.2 ⟨w, mem_filter.2 ⟨mem_univ _, hw⟩⟩)
  exact ((mem_filter.1 hu).2).trans (mem_filter.1 hv).2.symm

/- Let `n ≥ k`. In a history of `n` rounds in which each of the first `k` rounds pulls an arm of
largest index after the earlier rounds, every arm is pulled exactly once in the first `k`
rounds. -/
theorem pullCount_take_eq_one_of_isMaxOn_ucbIndex {δ : ℝ} {n : ℕ} (hn : k ≤ n) {h : History k n}
    (hmax : ∀ u : Fin n, (u : ℕ) < k →
      IsMaxOn (UCB.ucbIndex δ (Fin.take u u.isLt.le h)) Set.univ (h u).1)
    (i : Fin k) : pullCount i (Fin.take k hn h) = 1 := by
  refine pullCount_eq_one_of_isMaxOn_ucbIndex (δ := δ) (fun u ↦ ?_) i
  rw [Fin.take_take, Fin.take_apply]
  exact hmax (Fin.castLE hn u) u.isLt

/-- **UCB-E pulls each arm once in its first rounds.** Let $\nu$ be a stochastic bandit with $k$
arms, whose reward laws are any probability measures on $\mathbb{R}$, let $a$ be a real number and
let $n \ge k$. Let a policy $\pi$ and a recommendation rule $J$ follow UCB-E for the parameter
$a$, with any rule among tied arms: after every history $h$, the arm that $\pi$ pulls next has,
with probability $1$, the largest index, where an arm never pulled in $h$ has the index $+\infty$
and an arm pulled $s \ge 1$ times in $h$ has as index the mean of its rewards in $h$ plus
$\sqrt{a / s}$ (with $\sqrt{x} = 0$ for $x < 0$); and $J(h)$ is an arm of largest mean reward in
$h$, an arm never pulled counting $0$. Then, under the law of $n$ rounds of $\pi$ on $\nu$, almost
surely each arm is pulled exactly once in the rounds $1, \dots, k$.

Source: [J.-Y. Audibert, S. Bubeck and R. Munos, *Best Arm Identification in Multi-Armed Bandits*
(Section 3, Figure 2, p. 4)][audibert2010best]. The source takes $a > 0$ and rewards in $[0, 1]$,
and gives an arm not yet pulled the index $+\infty$; here $a$ is any real number and the reward
laws are any probability measures on $\mathbb{R}$. The consequence is derived here. -/
theorem IsUCBE.ae_pullCount_take_eq_one (hπ : IsUCBE a π J) (ν : StochasticBandit k) {n : ℕ}
    (hn : k ≤ n) : ∀ᵐ h ∂canonicalLaw ν π n, ∀ i, pullCount i (Fin.take k hn h) = 1 := by
  filter_upwards [ae_all_iff.2 (hπ.ae_isMaxOn_canonicalLaw ν (n := n))] with h hh
  exact pullCount_take_eq_one_of_isMaxOn_ucbIndex hn fun u _ ↦ hh u

/- So, on any stochastic bandit with `k` arms, after `n ≥ k` rounds of a policy that follows the
sampling rule of UCB-E, almost surely every arm has been pulled: the mean rewards compared by the
recommendation rule are means of observed rewards. -/
theorem IsUCBE.ae_pullCount_pos (hπ : IsUCBE a π J) (ν : StochasticBandit k) {n : ℕ}
    (hn : k ≤ n) : ∀ᵐ h ∂canonicalLaw ν π n, ∀ i, 0 < pullCount i h := by
  filter_upwards [hπ.ae_pullCount_take_eq_one ν hn] with h hh i
  obtain ⟨u, hu⟩ := card_pos.1 (Nat.lt_of_lt_of_eq Nat.zero_lt_one (hh i).symm)
  refine card_pos.2 ⟨Fin.castLE hn u, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  simpa [Fin.take_apply] using (mem_filter.1 hu).2

end Cslib.MachineLearning.Bandit
