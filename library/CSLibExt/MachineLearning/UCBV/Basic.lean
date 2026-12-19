/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB.Basic

/-!
# UCB-V

UCB-V, the index policy of Audibert, Munos and Szepesvári, plays in each round an arm with the
largest upper confidence bound

$$B_{i,s,t} = \bar X_{i,s} + \sqrt{\frac{2 V_{i,s} \mathcal E_{s,t}}{s}}
+ c\,\frac{3 b \mathcal E_{s,t}}{s},$$

where $s$ is the number of plays of arm $i$, $\bar X_{i,s}$ and $V_{i,s}$ are the empirical mean
and the empirical variance of its rewards, $\mathcal E$ is the exploration function, and the bound
of an arm not yet played is $+\infty$.

This file defines the empirical variance of the first $s$ terms of a real sequence, with divisor
$s$, the bound $B$, and the index of each arm after a history, read off the rewards of that arm in
the history. A policy is a UCB-V policy when, after every history, the law of the next arm is
concentrated on the arms of largest index; every rule among arms of equal index, deterministic or
randomized, is allowed. The policy that breaks ties toward the least arm is one of them, and it is
measurable. A UCB-V policy plays an arm not yet played while there is one, and it plays the arm
of largest index when that arm is unique. A deterministic rule that always plays an arm of largest
index plays each arm once in the first $k$ rounds on any reward stacks, and each arm at least once
from then on.

## Conventions

Arms are numbered $0, \dots, k - 1$ and rounds from $0$: the arm chosen after a history of $t$
rounds is played at time $t + 1$, so the bound of an arm played $s$ times then uses
$\mathcal E_{s,t+1}$. A division by $0$ is $0$, and the square root of a negative number is $0$.

## References

* [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using variance
  estimates in multi-armed bandits*][variance2009audibert]
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit

namespace Cslib.MachineLearning.UCBV

variable {k : ℕ}

/-! ### The empirical variance and the bound -/

/- The empirical variance `(∑ m < s, (r m - r̄)²) / s` of the first `s` terms of the sequence `r`,
where `r̄` is their mean `UCB.empMean r s`; it is `0` for `s = 0`. -/
noncomputable def empVariance (r : ℕ → ℝ) (s : ℕ) : ℝ :=
  (∑ m ∈ range s, (r m - UCB.empMean r s) ^ 2) / s

theorem empVariance_nonneg (r : ℕ → ℝ) (s : ℕ) : 0 ≤ empVariance r s :=
  div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg s)

/- The empirical variance is the mean of the squares minus the square of the mean, for every `s`,
both sides being `0` for `s = 0`. -/
theorem empVariance_eq_sub_sq (r : ℕ → ℝ) (s : ℕ) :
    empVariance r s = (∑ m ∈ range s, r m ^ 2) / s - UCB.empMean r s ^ 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [empVariance, UCB.empMean]
  have hs' : (s : ℝ) ≠ 0 := by positivity
  have hsum : ∑ m ∈ range s, r m = s * UCB.empMean r s := by
    rw [UCB.empMean]
    field_simp
  have hsq : ∑ m ∈ range s, (r m - UCB.empMean r s) ^ 2 =
      ∑ m ∈ range s, r m ^ 2 - s * UCB.empMean r s ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_range, nsmul_eq_mul, hsum]
    ring
  rw [empVariance, hsq]
  field_simp

/- The UCB-V bound `r̄ + √(2 V E s τ / s) + c * (3 b E s τ / s)` of an arm whose rewards are the
sequence `r`, after `s` plays, at time `τ`, where `r̄` and `V` are the empirical mean and the
empirical variance of the first `s` rewards. -/
noncomputable def ucbvBound (b c : ℝ) (E : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (s τ : ℕ) : ℝ :=
  UCB.empMean r s + √(2 * empVariance r s * E s τ / s) + c * (3 * b * E s τ / s)

private theorem empMean_congr {r r' : ℕ → ℝ} {s : ℕ} (h : ∀ m < s, r m = r' m) :
    UCB.empMean r s = UCB.empMean r' s := by
  rw [UCB.empMean, UCB.empMean, sum_congr rfl fun m hm ↦ h m (mem_range.1 hm)]

private theorem ucbvBound_congr (b c : ℝ) (E : ℕ → ℕ → ℝ) {r r' : ℕ → ℝ} {s : ℕ}
    (h : ∀ m < s, r m = r' m) (τ : ℕ) : ucbvBound b c E r s τ = ucbvBound b c E r' s τ := by
  have hv : empVariance r s = empVariance r' s := by
    rw [empVariance, empVariance, empMean_congr h,
      sum_congr rfl fun m hm ↦ by rw [h m (mem_range.1 hm)]]
  rw [ucbvBound, ucbvBound, empMean_congr h, hv]

/-! ### The index -/

/- The UCB-V index of arm `i` after the history `h` of `t` rounds: `⊤` if `i` is not played in `h`,
and otherwise the bound of the rewards of `i` read off `h` (`nthReward i h`) after its
`pullCount i h` plays, at time `t + 1`. -/
noncomputable def ucbvIndex (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ} (h : History k t) (i : Fin k) :
    EReal :=
  if pullCount i h = 0 then ⊤
  else ((ucbvBound b c E (nthReward i h) (pullCount i h) (t + 1) : ℝ) : EReal)

theorem ucbvIndex_eq_top_iff (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ} (h : History k t) (i : Fin k) :
    ucbvIndex b c E h i = ⊤ ↔ pullCount i h = 0 := by
  unfold ucbvIndex
  split_ifs with hi <;> simp [hi]

theorem ucbvIndex_of_pullCount_ne_zero (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ} {h : History k t}
    {i : Fin k} (hi : pullCount i h ≠ 0) :
    ucbvIndex b c E h i = ((ucbvBound b c E (nthReward i h) (pullCount i h) (t + 1) : ℝ) : EReal) :=
  ite_eq_right hi

/- An arm of largest index after `h` has not been played in `h` when some arm has not. -/
private theorem pullCount_eq_zero_of_le (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ} {h : History k t}
    {i j : Fin k} (hj : pullCount j h = 0) (hi : ucbvIndex b c E h j ≤ ucbvIndex b c E h i) :
    pullCount i h = 0 := by
  rwa [(ucbvIndex_eq_top_iff b c E h j).2 hj, top_le_iff, ucbvIndex_eq_top_iff] at hi

/- On the stacks `x`, the index of arm `i` in the history of a deterministic policy is the UCB-V
bound of the first `pullCount i` entries of arm `i`'s stack. -/
theorem ucbvIndex_detRun (b c : ℝ) (E : ℕ → ℕ → ℝ) (f : ∀ t, History k t → Fin k)
    (x : ℕ → Fin k → ℝ) (n : ℕ) (i : Fin k) :
    ucbvIndex b c E (detRun f x n) i =
      if pullCount i (detRun f x n) = 0 then ⊤
      else ((ucbvBound b c E (fun m ↦ x m i) (pullCount i (detRun f x n)) (n + 1) : ℝ) :
        EReal) := by
  rw [ucbvIndex, ucbvBound_congr b c E (r' := fun m ↦ x m i) (fun m hm ↦ by
    rw [nthReward_detRun, ite_eq_left hm])]

/-! ### UCB-V policies -/

/-- **UCB-V.** Let $k \ge 0$, let $b, c \in \mathbb R$, and let
$\mathcal E = (\mathcal E_{s,t})_{s, t \ge 0}$ be real numbers, the exploration function. For a
real sequence $x_1, x_2, \dots$ and $s \ge 1$ let

$$\bar x_s = \frac1s \sum_{m=1}^s x_m \qquad\text{and}\qquad
V_s = \frac1s \sum_{m=1}^s \bigl(x_m - \bar x_s\bigr)^2$$

be the empirical mean and the empirical variance of its first $s$ terms. Let $h$ be a history of
$t \ge 0$ rounds of a bandit with arms $0, \dots, k - 1$, let $T_i(h)$ be the number of rounds of
$h$ in which arm $i$ is played, and let $X_{i,1}, \dots, X_{i,T_i(h)}$ be the rewards of those
rounds, in order. The index of arm $i$ after $h$ is $+\infty$ if $T_i(h) = 0$, and otherwise, with
$s = T_i(h)$,

$$\bar X_{i,s} + \sqrt{\frac{2 V_{i,s} \mathcal E_{s,t+1}}{s}}
+ c\,\frac{3 b \mathcal E_{s,t+1}}{s},$$

where $\bar X_{i,s}$ and $V_{i,s}$ are the empirical mean and the empirical variance of
$X_{i,1}, \dots, X_{i,s}$, and the square root of a negative number is $0$. A policy
$\pi = (\pi_t)_{t \ge 1}$ for $k$ arms is a UCB-V policy if, for every $t \ge 0$ and every
history $h$ of $t$ rounds, $\pi_{t+1}(h)$-almost every arm $i$ has an index at least that of every
arm $j$: the law of the arm of round $t + 1$ is concentrated on the arms of largest index. Any rule
among arms of equal index is allowed, deterministic or randomized, and it may depend on the
history. With no arm there is no policy.

The source takes $k > 2$, $b > 0$, rewards in $[0, b]$, $c \ge 0$, and
$\mathcal E \ge 0$ with $t \mapsto \mathcal E_{s,t}$ nondecreasing for every $s$, a special case.
Its policies are maps from histories to arms, which fix the arm, so randomized rules among arms of
equal index are an extension. It writes the bound for every $s$ with $1/0 = +\infty$, and says that
the bound of an arm stays infinite until the arm is first chosen; here the index of an arm not yet
played is set to $+\infty$.

Source: [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits* (Section 1, p. 2; Section 3, the sample means and
variances, Eq. (6) and the UCB-V policy, pp. 6–7)][variance2009audibert]. -/
def IsUCBV (b c : ℝ) (E : ℕ → ℕ → ℝ) (π : Policy k) : Prop :=
  ∀ (t : ℕ) (h : History k t), ∀ᵐ i ∂π.kernel t h, ∀ j,
    ucbvIndex b c E h j ≤ ucbvIndex b c E h i

/- A policy whose kernels are the point masses at the arms chosen by measurable rules `f t` is a
UCB-V policy exactly when every `f t h` has the largest index after `h`. -/
theorem isUCBV_iff_of_kernel_eq_deterministic (b c : ℝ) (E : ℕ → ℕ → ℝ) {π : Policy k}
    {f : ∀ t, History k t → Fin k} (hf : ∀ t, Measurable (f t))
    (hπ : ∀ t, π.kernel t = Kernel.deterministic (f t) (hf t)) :
    IsUCBV b c E π ↔
      ∀ (t : ℕ) (h : History k t) (j : Fin k), ucbvIndex b c E h j ≤ ucbvIndex b c E h (f t h) := by
  refine forall_congr' fun t ↦ forall_congr' fun h ↦ ?_
  rw [hπ t, Kernel.deterministic_apply, ae_dirac_eq, Filter.eventually_pure]

/-- **A UCB-V policy plays an arm not yet played while there is one.** Let $\pi$ be a UCB-V policy
for $k$ arms, with constants $b, c$ and exploration function $\mathcal E$, and let $h$ be a history
of $t \ge 0$ rounds in which some arm is not played. Then $\pi_{t+1}(h)$-almost every arm is not
played in $h$: the arm of round $t + 1$ is almost surely one not yet played.

Source: [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits* (Section 3.1, p. 7)][variance2009audibert], which
notes that the bound of an arm not yet chosen is infinite; the statement is derived here. -/
theorem IsUCBV.ae_pullCount_eq_zero {b c : ℝ} {E : ℕ → ℕ → ℝ} {π : Policy k}
    (hπ : IsUCBV b c E π) {t : ℕ} {h : History k t} {j : Fin k} (hj : pullCount j h = 0) :
    ∀ᵐ i ∂π.kernel t h, pullCount i h = 0 := by
  filter_upwards [hπ t h] with i hi
  exact pullCount_eq_zero_of_le b c E hj (hi j)

/-- **A UCB-V policy plays the unique arm of largest index.** Let $\pi$ be a UCB-V policy for $k$
arms, with constants $b, c$ and exploration function $\mathcal E$, let $h$ be a history of $t \ge 0$
rounds, and let $i$ be an arm whose UCB-V index after $h$ is larger than that of every other arm.
Then $\pi_{t+1}(h)$ is the point mass at $i$, whatever the rule of $\pi$ among arms of equal index.

Source: [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits* (Section 3.1, p. 7)][variance2009audibert], whose policy
plays an arm maximizing the bound; the statement is derived here. -/
theorem IsUCBV.kernel_eq_dirac {b c : ℝ} {E : ℕ → ℕ → ℝ} {π : Policy k} (hπ : IsUCBV b c E π)
    {t : ℕ} {h : History k t} {i : Fin k}
    (hi : ∀ j ≠ i, ucbvIndex b c E h j < ucbvIndex b c E h i) :
    π.kernel t h = Measure.dirac i := by
  have hae : π.kernel t h {i}ᶜ = 0 := by
    have h' : ∀ᵐ l ∂π.kernel t h, l = i := by
      filter_upwards [hπ t h] with l hl
      by_contra hne
      exact (hi l hne).not_ge (hl i)
    rw [ae_iff] at h'
    simpa [Set.compl_def] using h'
  refine Measure.ext_iff_singleton.2 fun j ↦ ?_
  by_cases hji : j = i
  · subst hji
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton j),
      ← prob_compl_eq_zero_iff (measurableSet_singleton j)]
    exact hae
  · rw [Measure.dirac_apply' i (measurableSet_singleton j),
      Set.indicator_of_notMem (fun h ↦ hji (Set.mem_singleton_iff.1 h).symm)]
    exact measure_mono_null (Set.singleton_subset_iff.2 hji) hae

/-! ### Deterministic rules on reward stacks -/

/- While fewer than `k` rounds are played, a rule that plays an arm of largest index plays each arm
at most once. -/
theorem pullCount_detRun_le_one {b c : ℝ} {E : ℕ → ℕ → ℝ} {f : ∀ t, History k t → Fin k}
    (hf : ∀ (t : ℕ) (h : History k t) (j : Fin k), ucbvIndex b c E h j ≤ ucbvIndex b c E h (f t h))
    (x : ℕ → Fin k → ℝ) : ∀ n ≤ k, ∀ i, pullCount i (detRun f x n) ≤ 1
  | 0, _, i => by simp [detRun, pullCount]
  | n + 1, hn, i => by
    have ih := pullCount_detRun_le_one hf x n (by omega)
    obtain ⟨j, hj⟩ : ∃ j, pullCount j (detRun f x n) = 0 := by
      by_contra hne
      simp only [not_exists] at hne
      have hk : k ≤ n := by
        calc k = ∑ _j : Fin k, 1 := by simp
          _ ≤ ∑ j, pullCount j (detRun f x n) :=
            sum_le_sum fun j _ ↦ Nat.one_le_iff_ne_zero.2 (hne j)
          _ = n := sum_pullCount _
      omega
    have ha := pullCount_eq_zero_of_le b c E hj (hf n (detRun f x n) j)
    rw [detRun_succ, pullCount_snoc]
    split_ifs with hai
    · rw [← hai, ha]
    · simpa using ih i

/-- **A deterministic UCB-V rule plays each arm once in the first $k$ rounds.** Let $b, c$ be real
numbers and $\mathcal E$ an exploration function, and let $f = (f_t)_{t \ge 0}$ be a rule that,
after every history $h$ of $t$ rounds, plays an arm $f_t(h)$ whose UCB-V index after $h$ is at least
that of every arm, the index of an arm not played in $h$ being $+\infty$ and that of an arm played
in $h$ a real number. Let $x = (x_{s,j})$ be real reward stacks and let $H_n$ be the history of $n$
rounds that $f$ produces on $x$, round $t + 1$ playing the arm $a = f_t(H_t)$ and receiving the next
unused entry of the stack of $a$. Then every arm is played exactly once in $H_k$.

Source: [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits* (Section 3.1, p. 7)][variance2009audibert], which says
that the policy first tries every arm at least once, one arm after the other; the statement is
derived here. -/
theorem pullCount_detRun_eq_one {b c : ℝ} {E : ℕ → ℕ → ℝ} {f : ∀ t, History k t → Fin k}
    (hf : ∀ (t : ℕ) (h : History k t) (j : Fin k), ucbvIndex b c E h j ≤ ucbvIndex b c E h (f t h))
    (x : ℕ → Fin k → ℝ) (i : Fin k) : pullCount i (detRun f x k) = 1 := by
  have hle := pullCount_detRun_le_one hf x k le_rfl
  have hsum : ∑ j, pullCount j (detRun f x k) = ∑ _j : Fin k, 1 := by
    rw [sum_pullCount]
    simp
  exact (sum_eq_sum_iff_of_le fun j _ ↦ hle j).1 hsum i (mem_univ i)

/-- **A deterministic UCB-V rule has played every arm after $k$ rounds.** Let $b, c$ be real
numbers and $\mathcal E$ an exploration function, and let $f = (f_t)_{t \ge 0}$ be a rule that,
after every history $h$ of $t$ rounds, plays an arm $f_t(h)$ whose UCB-V index after $h$ is at least
that of every arm, the index of an arm not played in $h$ being $+\infty$ and that of an arm played
in $h$ a real number. Let $x = (x_{s,j})$ be real reward stacks and let $H_n$ be the history of $n$
rounds that $f$ produces on $x$, round $t + 1$ playing the arm $a = f_t(H_t)$ and receiving the next
unused entry of the stack of $a$. Then for every $n \ge k$ every arm is played at least once in
$H_n$.

Source: [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits* (Section 3.1, p. 7)][variance2009audibert], which says
that the policy first tries every arm at least once, one arm after the other; the statement is
derived here. -/
theorem one_le_pullCount_detRun {b c : ℝ} {E : ℕ → ℕ → ℝ} {f : ∀ t, History k t → Fin k}
    (hf : ∀ (t : ℕ) (h : History k t) (j : Fin k), ucbvIndex b c E h j ≤ ucbvIndex b c E h (f t h))
    (x : ℕ → Fin k → ℝ) {n : ℕ} (hn : k ≤ n) (i : Fin k) : 1 ≤ pullCount i (detRun f x n) := by
  induction n, hn using Nat.le_induction with
  | base => exact (pullCount_detRun_eq_one hf x i).ge
  | succ n _ ih =>
    rw [detRun_succ, pullCount_snoc]
    omega

/-! ### The least arm of largest index -/

/- The arm chosen after the history `h`: the least arm at which the index is largest. -/
noncomputable def ucbvArm [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ} (h : History k t) :
    Fin k :=
  ((List.finRange k).argmax (ucbvIndex b c E h)).getD 0

private theorem argmax_ucbvIndex_eq_some_ucbvArm [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ}
    (h : History k t) :
    (List.finRange k).argmax (ucbvIndex b c E h) = some (ucbvArm b c E h) := by
  obtain ⟨m, hm⟩ : ∃ m, (List.finRange k).argmax (ucbvIndex b c E h) = some m := by
    refine Option.ne_none_iff_exists'.mp fun h' ↦ ?_
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
    exact NeZero.ne k h'
  rw [ucbvArm, hm, Option.getD_some]

theorem ucbvIndex_le_ucbvArm [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ} (h : History k t)
    (i : Fin k) : ucbvIndex b c E h i ≤ ucbvIndex b c E h (ucbvArm b c E h) :=
  List.le_of_mem_argmax (List.mem_finRange i) (argmax_ucbvIndex_eq_some_ucbvArm b c E h)

/- The arm chosen is at most every arm whose index is at least its own. -/
theorem ucbvArm_le_of_ucbvIndex_le [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ}
    {h : History k t} {i : Fin k} (hi : ucbvIndex b c E h (ucbvArm b c E h) ≤ ucbvIndex b c E h i) :
    ucbvArm b c E h ≤ i := by
  have h' := (List.argmax_eq_some_iff.1 (argmax_ucbvIndex_eq_some_ucbvArm b c E h)).2.2 i
    (List.mem_finRange i) hi
  rw [List.idxOf_finRange, List.idxOf_finRange] at h'
  exact Fin.le_def.2 h'

/-! ### Measurability -/

private theorem measurable_empMean_nthReward {t : ℕ} (i : Fin k) (s : ℕ) :
    Measurable fun h : History k t ↦ UCB.empMean (nthReward i h) s :=
  (Finset.measurable_sum _ fun m _ ↦ measurable_nthReward i m).div_const _

private theorem measurable_ucbvBound_nthReward (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ} (i : Fin k)
    (s τ : ℕ) : Measurable fun h : History k t ↦ ucbvBound b c E (nthReward i h) s τ := by
  have hv : Measurable fun h : History k t ↦ empVariance (nthReward i h) s :=
    (Finset.measurable_sum _ fun m _ ↦
      ((measurable_nthReward i m).sub (measurable_empMean_nthReward i s)).pow_const 2).div_const _
  exact ((measurable_empMean_nthReward i s).add
    (((hv.const_mul 2).mul_const _).div_const _).sqrt).add measurable_const

theorem measurable_ucbvIndex (b c : ℝ) (E : ℕ → ℕ → ℝ) {t : ℕ} (i : Fin k) :
    Measurable fun h : History k t ↦ ucbvIndex b c E h i := by
  let F : History k t × ℕ → EReal := fun p ↦
    if p.2 = 0 then ⊤ else ((ucbvBound b c E (nthReward i p.1) p.2 (t + 1) : ℝ) : EReal)
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left fun s ↦ ?_
    by_cases hs : s = 0
    · simp only [F, hs, ↓reduceIte]
      exact measurable_const
    · simp only [F, hs, ↓reduceIte]
      exact measurable_coe_real_ereal.comp (measurable_ucbvBound_nthReward b c E i s (t + 1))
  exact hF.comp (measurable_id.prodMk (measurable_pullCount i))

theorem measurable_ucbvArm [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) (t : ℕ) :
    Measurable (ucbvArm b c E : History k t → Fin k) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hset : (ucbvArm b c E : History k t → Fin k) ⁻¹' {m} =
      {h | (∀ a : Fin k, ucbvIndex b c E h a ≤ ucbvIndex b c E h m) ∧
        ∀ a : Fin k, ucbvIndex b c E h m ≤ ucbvIndex b c E h a →
          (List.finRange k).idxOf m ≤ (List.finRange k).idxOf a} := by
    ext h
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ← Option.some.injEq,
      ← argmax_ucbvIndex_eq_some_ucbvArm, List.argmax_eq_some_iff]
    simp only [List.mem_finRange, true_and, true_implies]
  rw [hset]
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_ucbvIndex b c E a) (measurable_ucbvIndex b c E m))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_ucbvIndex b c E m) (measurable_ucbvIndex b c E a))

/-! ### UCB-V with ties broken toward the least arm -/

/-- **UCB-V with ties broken toward the least arm.** Let $k \ge 1$, let $b, c \in \mathbb R$, and
let $\mathcal E = (\mathcal E_{s,t})_{s, t \ge 0}$ be real numbers, the exploration function. For a
history $h$ of $t \ge 0$ rounds of a bandit with arms $0, \dots, k - 1$, let the UCB-V index of arm
$i$ after $h$ be $+\infty$ if arm $i$ is not played in $h$, and otherwise

$$\bar X_{i,s} + \sqrt{\frac{2 V_{i,s} \mathcal E_{s,t+1}}{s}}
+ c\,\frac{3 b \mathcal E_{s,t+1}}{s},$$

where $s \ge 1$ is the number of rounds of $h$ in which arm $i$ is played, $\bar X_{i,s}$ and
$V_{i,s} = \frac1s \sum_{m=1}^s (X_{i,m} - \bar X_{i,s})^2$ are the empirical mean and the empirical
variance of the rewards $X_{i,1}, \dots, X_{i,s}$ of those rounds, and the square root of a negative
number is $0$. The policy $\pi = (\pi_t)_{t \ge 1}$ maps each history $h$ of $t$ rounds to the point
mass $\pi_{t+1}(h)$ at the least arm whose index after $h$ is at least that of every arm. Each
$\pi_{t+1}$ is a probability kernel, since that arm is a measurable function of the history.

The source fixes no rule among arms of equal bound; the least such arm is taken here. It takes
$k > 2$, $b > 0$, rewards in $[0, b]$, $c \ge 0$, and $\mathcal E \ge 0$ with
$t \mapsto \mathcal E_{s,t}$ nondecreasing for every $s$, a special case.

Source: [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits* (Section 3, Eq. (6) and the UCB-V policy,
pp. 6–7)][variance2009audibert]. -/
noncomputable def ucbv [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) : Policy k where
  kernel t := Kernel.deterministic (ucbvArm b c E) (measurable_ucbvArm b c E t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_ucbvArm b c E t)

theorem ucbv_kernel [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) (t : ℕ) :
    (ucbv (k := k) b c E).kernel t =
      Kernel.deterministic (ucbvArm b c E) (measurable_ucbvArm b c E t) := rfl

/-- **UCB-V with ties broken toward the least arm is a UCB-V policy.** Let $k \ge 1$, let
$b, c \in \mathbb R$, and let $\mathcal E$ be an exploration function. The policy that plays, after
each history, the least arm of largest UCB-V index is a UCB-V policy: after every history it plays
an arm whose index is at least that of every arm.

Source: [J.-Y. Audibert, R. Munos and Cs. Szepesvári, *Exploration–exploitation tradeoff using
variance estimates in multi-armed bandits* (Section 3.1, p. 7)][variance2009audibert], whose policy
plays an arm maximizing the bound and fixes no rule among arms of equal bound; the statement is
derived here. -/
theorem isUCBV_ucbv [NeZero k] (b c : ℝ) (E : ℕ → ℕ → ℝ) : IsUCBV b c E (ucbv (k := k) b c E) :=
  (isUCBV_iff_of_kernel_eq_deterministic b c E (measurable_ucbvArm b c E) (ucbv_kernel b c E)).2
    fun _ h j ↦ ucbvIndex_le_ucbvArm b c E h j

end Cslib.MachineLearning.UCBV
