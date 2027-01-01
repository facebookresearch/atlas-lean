/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel

/-!
# Late rewards credited to the current action

A reward often arrives some steps after the action that earned it, without a label. A learner that
credits each reward to the action it is playing when the reward arrives can misorder the actions.
What does it see?

**Setting.** Two actions $0$ and $1$ have the mean rewards $\mu_0$ and $\mu_1$. The reward of the
step $t - d$ arrives at the step $t$, for a delay $d \ge 0$, and is credited to the current action
$a_t$. The mean of the reward that arrives, given the earlier action $a_{t - d} = i$ and the current
action $a_t = j$, is assumed to be $\mu_i$ for every pair of positive probability; the theorems are
about the resulting tables and means, and do not derive this assumption for actions that react to
rewards. The credited means $m_1$ and $m_0$ of the reward that arrives at the steps where the
current action is $1$ or $0$ are compared, under a law, or the frequencies over a window of times,
of the pair $(a_{t - d}, a_t)$ in which both current actions have positive probability. They are
means, not noisy estimates from one run.

* `creditedMean`, `seenDifference`: the credited means and their difference $m_1 - m_0$.
* `seen_difference`: when both current actions have positive probability, $m_1 - m_0$ is
  $\mu_1 - \mu_0$ times the covariance of the earlier and the current action divided by the variance
  of the current action, and for nonnegative weights its absolute value is at most
  $|\mu_1 - \mu_0|$.
* `independent_actions`: for independent earlier and current actions with both current actions
  possible, $m_1 - m_0 = 0$; with no delay, $m_1 - m_0 = \mu_1 - \mu_0$.
* `pairTable`, `credited_average`: for a fixed sequence of actions, the frequencies of the pairs
  over a window of times give the average of the mean rewards credited to each action.
* `blockAction`, `blocks`: for actions that alternate in blocks of $m \ge 1$ steps, over a whole
  period after the first one, $m_1 - m_0 = (1 - 2d/m)(\mu_1 - \mu_0)$ for $d \le m$, and
  $m_1 - m_0 = \mu_1 - \mu_0$ when the first $w$ steps of each block, $d \le w < m$, are left out.
* `keepMatrix`, `keepTable`, `keeping`: for the two-state Markov chain that keeps its action with
  probability $\rho$, started from the uniform law, $m_1 - m_0 = (2\rho - 1)^d (\mu_1 - \mu_0)$.
* `random_delay`: for a finite mixture over the delay of tables with the same law of the current
  action, the seen difference is the mean over the delay of the seen differences.

**Reading.** Suppose that each late reward is credited to the current action, that the mean of the
arriving reward given both actions is that of the earlier action, and that both current actions have
positive probability. Then the credited means show the true difference $\mu_1 - \mu_0$ only as far
as the actions repeat themselves: they show $\mu_1 - \mu_0$ times the covariance of the earlier and
the current action divided by the variance of the current action, and never more in absolute value
than the true difference. With no delay they show the true difference. With actions drawn
independently from one law at each step and a fixed delay $d \ge 1$, the law of the pair gives the
difference $0$. With blocks of $m$ steps, over a whole period after the first one and for $0 \le d
\le m$, the factor is $1 - 2d/m$: positive for $2d < m$, $0$ for $2d = m$ and negative for $2d > m$,
and with a negative factor and $\mu_0 \ne \mu_1$ the two actions appear in the wrong order; when the
action changes at every step and $d = 1$, the factor is $-1$. Over such a period, leaving out the
first $w$ steps of each block, with $d \le w < m$, gives the true difference from $2(m - w)$ of the
$2m$ steps. For the two-state Markov chain that keeps its action with probability $\rho \in [0, 1]$,
started from the uniform law, the factor is $(2\rho - 1)^d$, negative for $\rho < 1/2$ and odd $d$.

**Not claimed:** a general statement on actions that react to the rewards; more than two actions;
the noise of the estimates or their convergence along one run; how to find the delay. The covariance
formula assumes both current actions have positive probability. The credited mean of an absent
action is $0$ by the convention $x/0=0$.

## References

* J. D. Angrist and J.-S. Pischke, *Mostly Harmless Econometrics: An Empiricist's Companion*,
  Princeton University Press, 2009, for the omitted-variables bias formula.
* J. M. Wooldridge, *Introductory Econometrics: A Modern Approach*, 7th ed., Cengage Learning, 2020,
  for the omitted-variables bias formula in the sample.
-/

@[expose] public section

namespace MathlibExt.Probability.Decision.LateCredit

open Finset MathlibExt.Probability.FiniteProbability

/-- **The mean reward credited to the current action.** For real weights $w(i, j)$ on pairs of
actions $i, j \in \{0, 1\}$ and mean rewards $\mu_0, \mu_1$ of the two actions, the number $\sum_i
w(i, j) \mu_i / \sum_i w(i, j)$, and $0$ when $\sum_i w(i, j) = 0$. If $w$ is the joint law of the
earlier and current actions, $\sum_i w(i,j)>0$ and the arriving reward has conditional mean $\mu_i$
on each positive-mass pair $(i,j)$, the formula gives its conditional mean given current action $j$.

Source: introduced here. -/
noncomputable def creditedMean (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  (∑ i, w i j * μ i) / ∑ i, w i j

/-- **The difference between the two actions that a learner sees.** For real weights $w(i,j)$ on
earlier and current actions $i,j\in\{0,1\}$ and mean rewards $\mu_i$, the difference $m_1-m_0$ with
$m_j=(\sum_i w(i,j)\mu_i)/(\sum_i w(i,j))$, read as zero for a zero denominator in that column.

Source: introduced here. -/
noncomputable def seenDifference (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ) : ℝ :=
  creditedMean w μ 1 - creditedMean w μ 0

/-- **For a law of the pair of the earlier and the current action under which both current actions
have positive probability, and rewards whose mean given both actions is that of the earlier action,
the difference of the means credited to the current actions is the true difference $\mu_1 - \mu_0$
times $P(\text{earlier } 1 \mid \text{current } 1) - P(\text{earlier } 1 \mid \text{current } 0)$,
that is, times the covariance of the two actions divided by the variance of the current action, and
its absolute value is at most $|\mu_1 - \mu_0|$.** Let $w(i, j)$, for actions $i, j \in \{0, 1\}$,
be real weights with $\sum_{i,j} w(i, j) = 1$, $q_0 = \sum_i w(i, 0) > 0$ and
$q_1 = \sum_i w(i, 1) > 0$. For nonnegative weights, $w(i, j)$ is the probability that the action
$d$ steps earlier is $i$ and the current action is $j$: in a sequence of plays, the law of this pair
of actions, or, over a window of times, the frequency of each pair. Let $\mu_0$ and $\mu_1$ be the
mean rewards of the two actions. The credited mean of the current action $j$ is
$m_j = \sum_i w(i, j) \mu_i / \sum_i w(i, j)$; when the mean of the reward that arrives, given both
actions, is the mean reward of the earlier action, it is the mean of the reward that arrives at the
steps where $j$ is played. The seen difference is $m_1 - m_0$. Write $X$ and $Y$ for the earlier and
the current action as numbers $0$ or $1$, with covariance $\mathrm{Cov}(X, Y)$ and variance
$\mathrm{Var}(Y)$ under $w$.

1. $m_1 - m_0 = (\mu_1 - \mu_0) (w(1, 1) / q_1 - w(1, 0) / q_0)$.
2. $\mathrm{Var}(Y) = q_1 q_0$.
3. $m_1 - m_0 = (\mu_1 - \mu_0) \mathrm{Cov}(X, Y) / \mathrm{Var}(Y)$.
4. If every $w(i, j) \ge 0$, then $|m_1 - m_0| \le |\mu_1 - \mu_0|$.

Items 1 to 3 hold for weights of any sign.

Source: for a law of the pair, that is for nonnegative weights, among them the frequencies of the
pairs over a window of times, items 1 and 3 are the omitted-variables bias formula of a regression:
the regression of the mean $\mu_0 + (\mu_1 - \mu_0) X$ of the arriving reward on $Y$ alone has the
slope $m_1 - m_0$, the coefficient $0$ of $Y$ in the regression on $X$ and $Y$ plus $\mu_1 - \mu_0$
times the slope $\mathrm{Cov}(X, Y)/\mathrm{Var}(Y) = P(X = 1 \mid Y = 1) - P(X = 1 \mid Y = 0)$ of
$X$ on $Y$: J. D. Angrist and J.-S. Pischke, *Mostly Harmless Econometrics: An Empiricist's
Companion*, Princeton University Press, 2009; J. M. Wooldridge, *Introductory Econometrics: A Modern
Approach*, 7th ed., Cengage Learning, 2020. Derived here: items 1 and 3 for weights of any sign with
the stated sums, and items 2 and 4, with their proofs. -/
theorem seen_difference (w : Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ) (hw : ∑ i, ∑ j, w i j = 1)
    (h0 : 0 < ∑ i, w i 0) (h1 : 0 < ∑ i, w i 1) :
    seenDifference w μ = (μ 1 - μ 0) * (w 1 1 / ∑ i, w i 1 - w 1 0 / ∑ i, w i 0) ∧
    variance (fun z : Fin 2 × Fin 2 => w z.1 z.2) (fun z => ((z.2 : ℕ) : ℝ)) =
      (∑ i, w i 1) * ∑ i, w i 0 ∧
    seenDifference w μ = (μ 1 - μ 0) *
      covariance (fun z : Fin 2 × Fin 2 => w z.1 z.2) (fun z => ((z.1 : ℕ) : ℝ))
        (fun z => ((z.2 : ℕ) : ℝ)) /
      variance (fun z : Fin 2 × Fin 2 => w z.1 z.2) (fun z => ((z.2 : ℕ) : ℝ)) ∧
    ((∀ i j, 0 ≤ w i j) → |seenDifference w μ| ≤ |μ 1 - μ 0|) := by
  simp only [Fin.sum_univ_two] at hw h0 h1 ⊢
  have hq0 : w 0 0 + w 1 0 ≠ 0 := h0.ne'
  have hq1 : w 0 1 + w 1 1 ≠ 0 := h1.ne'
  have hseen : seenDifference w μ =
      (μ 1 - μ 0) * (w 1 1 / (w 0 1 + w 1 1) - w 1 0 / (w 0 0 + w 1 0)) := by
    simp only [seenDifference, creditedMean, Fin.sum_univ_two]
    field_simp
    ring
  have hvar : variance (fun z : Fin 2 × Fin 2 => w z.1 z.2) (fun z => ((z.2 : ℕ) : ℝ)) =
      (w 0 1 + w 1 1) * (w 0 0 + w 1 0) := by
    simp only [variance, expectation, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
    linear_combination (w 0 1 + w 1 1) * (w 0 1 + w 1 1 - 1) * hw
  have hcov : covariance (fun z : Fin 2 × Fin 2 => w z.1 z.2) (fun z => ((z.1 : ℕ) : ℝ))
      (fun z => ((z.2 : ℕ) : ℝ)) = w 1 1 - (w 1 0 + w 1 1) * (w 0 1 + w 1 1) := by
    simp only [covariance, expectation, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
    linear_combination (w 1 0 + w 1 1) * (w 0 1 + w 1 1) * hw
  refine ⟨hseen, hvar, ?_, fun hnn => ?_⟩
  · rw [hvar, hseen, hcov, div_sub_div _ _ hq1 hq0, mul_div_assoc]
    congr 2
    linear_combination w 1 1 * hw
  · rw [hseen, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have ha0 : 0 ≤ w 1 1 / (w 0 1 + w 1 1) := div_nonneg (hnn 1 1) h1.le
    have ha1 : w 1 1 / (w 0 1 + w 1 1) ≤ 1 := by
      rw [div_le_one h1]; linarith [hnn 0 1]
    have hb0 : 0 ≤ w 1 0 / (w 0 0 + w 1 0) := div_nonneg (hnn 1 0) h0.le
    have hb1 : w 1 0 / (w 0 0 + w 1 0) ≤ 1 := by
      rw [div_le_one h0]; linarith [hnn 0 0]
    rw [abs_le]
    constructor <;> linarith

/-- **For credited means formed from the earlier action's mean reward, a product law gives zero
difference and a diagonal law gives the true difference, in each case when both current actions have
positive probability.** For real numbers $p_0, p_1$ and $p'_0, p'_1$ with $p'_0 \ne 0$ and $p'_1 \ne
0$ (for probability vectors, the laws of the earlier and of the current action), and mean rewards
$\mu_0, \mu_1$, write $m_j$ for the credited mean $\sum_i w(i, j) \mu_i / \sum_i w(i, j)$ of a table
$w$.

1. For $w(i,j)=p_i p'_j$, $m_1-m_0=0$, with division by zero read as zero. For probability vectors
   this is independence, possibly with different laws.
2. If $p_0 \ne 0$ and $p_1 \ne 0$, for $w(i, j) = p_i$ when $i = j$ and $0$ otherwise (no delay,
   $d = 0$), $m_1 - m_0 = \mu_1 - \mu_0$.

Source: derived here. -/
theorem independent_actions (p p' μ : Fin 2 → ℝ) (h0 : p' 0 ≠ 0) (h1 : p' 1 ≠ 0) :
    seenDifference (fun i j => p i * p' j) μ = 0 ∧
    (p 0 ≠ 0 → p 1 ≠ 0 → seenDifference (fun i j => if i = j then p i else 0) μ = μ 1 - μ 0) := by
  refine ⟨?_, fun hp0 hp1 => ?_⟩
  · have hj : ∀ j : Fin 2, p' j ≠ 0 → creditedMean (fun i j => p i * p' j) μ j =
        (p 0 * μ 0 + p 1 * μ 1) / (p 0 + p 1) := fun j hj => by
      simp only [creditedMean, Fin.sum_univ_two]
      rw [show p 0 * p' j * μ 0 + p 1 * p' j * μ 1 = p' j * (p 0 * μ 0 + p 1 * μ 1) by ring,
        show p 0 * p' j + p 1 * p' j = p' j * (p 0 + p 1) by ring, mul_div_mul_left _ _ hj]
    rw [seenDifference, hj 1 h1, hj 0 h0, sub_self]
  · simp only [seenDifference, creditedMean, Fin.sum_univ_two]
    simp
    field_simp

/-- **The frequency of the pairs of actions over a window of times.** For actions $a_t\in\{0,1\}$,
delay $d$ and a finite set $s$ of times, the fraction of times $t\in s$ with $a_{t-d}=i$ and
$a_t=j$, using $a_0$ for $t<d$ and zero for an empty window.

Source: introduced here. -/
noncomputable def pairTable (a : ℕ → Fin 2) (d : ℕ) (s : Finset ℕ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => (#{t ∈ s | a (t - d) = i ∧ a t = j} : ℝ) / #s

/-- **For a fixed sequence of actions, a delay $d$ and a window of times, the average over the
window of the mean rewards that arrive at the times where the current action is $j$ is the credited
mean of $j$ for the frequency of the pairs of actions over that window.** For a sequence of actions
$a_t \in \{0, 1\}$, a delay $d$, a finite set $s$ of times (where $a_{t - d}$ stands for $a_0$ when
$t < d$), mean rewards $\mu_0, \mu_1$ and an action $j$, let $w(i, k)$ be the frequency over $s$ of
the times $t$ with $a_{t - d} = i$ and $a_t = k$. Then

$$
\frac{\sum_{t \in s,\ a_t = j} \mu_{a_{t - d}}}{\#\{t \in s : a_t = j\}}
  = \frac{\sum_i w(i, j) \mu_i}{\sum_i w(i, j)},
$$

with zero frequencies for an empty window and both sides zero whenever $j$ is absent from $s$.

Source: derived here. -/
theorem credited_average (a : ℕ → Fin 2) (d : ℕ) (s : Finset ℕ) (μ : Fin 2 → ℝ) (j : Fin 2) :
    (∑ t ∈ s with a t = j, μ (a (t - d))) / #{t ∈ s | a t = j} =
      creditedMean (pairTable a d s) μ j := by
  classical
  have hcount : ∀ i : Fin 2, (#{t ∈ s | a (t - d) = i ∧ a t = j} : ℝ) =
      #{t ∈ s.filter (fun t => a t = j) | a (t - d) = i} := fun i => by
    rw [Finset.filter_filter]
    congr 2
    ext t
    simp only [mem_filter]
    tauto
  have hsum1 : ∑ i : Fin 2, (#{t ∈ s.filter (fun t => a t = j) | a (t - d) = i} : ℝ) * μ i =
      ∑ t ∈ s with a t = j, μ (a (t - d)) := by
    rw [← Finset.sum_fiberwise (s.filter fun t => a t = j) (fun t => a (t - d))
      (fun t => μ (a (t - d)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2], Finset.sum_const,
      nsmul_eq_mul]
  have hsum2 : ∑ i : Fin 2, (#{t ∈ s.filter (fun t => a t = j) | a (t - d) = i} : ℝ) =
      #{t ∈ s | a t = j} := by
    have h := Finset.sum_fiberwise (s.filter fun t => a t = j) (fun t => a (t - d))
      (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  rcases Nat.eq_zero_or_pos #s with hs | hs
  · have hs' : s = ∅ := Finset.card_eq_zero.1 hs
    subst hs'
    simp [creditedMean, pairTable]
  · have hs0 : (#s : ℝ) ≠ 0 := by positivity
    simp only [creditedMean, pairTable, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ hs0]
    simp only [hcount, hsum1, hsum2]

/-- **Actions that alternate in blocks of $m$ steps.** For $m\ge1$, play action $0$ when $\lfloor
t/m\rfloor$ is even and action $1$ when it is odd. For $m=0$ the natural-number quotient is zero and
the action is always $0$.

Source: introduced here. -/
def blockAction (m t : ℕ) : Fin 2 := if t / m % 2 = 0 then 0 else 1

-- The action at a time inside the `j`-th block.
private theorem blockAction_eq {m j t : ℕ} (h1 : m * j ≤ t) (h2 : t < m * (j + 1)) :
    blockAction m t = if j % 2 = 0 then 0 else 1 := by
  rw [blockAction, Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rwa [mul_comm])]

-- The remainder modulo `m` of a time inside the `j`-th block.
private theorem mod_eq_of_block {m j t : ℕ} (h1 : m * j ≤ t) (h2 : t < m * (j + 1)) :
    t % m = t - m * j := by
  have h := Nat.div_add_mod t m
  rw [Nat.div_eq_of_lt_le (by rwa [mul_comm]) (by rwa [mul_comm])] at h
  omega

-- The current and the earlier action inside one period that follows a first period.
private theorem block_actions {m d k t : ℕ} (hk : 1 ≤ k) (hd : d ≤ m)
    (h1 : 2 * m * k ≤ t) (h2 : t < 2 * m * k + 2 * m) :
    blockAction m t = (if t < 2 * m * k + m then 0 else 1) ∧
    blockAction m (t - d) =
      (if t < 2 * m * k + d then 1 else if t < 2 * m * k + m + d then 0 else 1) ∧
    t % m = (if t < 2 * m * k + m then t - 2 * m * k else t - 2 * m * k - m) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set L := 2 * m * (k' + 1) with hL
  have f1 : m * (2 * k' + 1) + m = L := by rw [hL]; ring
  have f2 : m * (2 * k' + 1 + 1) = L := by rw [hL]; ring
  have f3 : m * (2 * k' + 2) = L := by rw [hL]; ring
  have f4 : m * (2 * k' + 2 + 1) = L + m := by rw [hL]; ring
  have f5 : m * (2 * k' + 3) = L + m := by rw [hL]; ring
  have f6 : m * (2 * k' + 3 + 1) = L + 2 * m := by rw [hL]; ring
  have p1 : (2 * k' + 1) % 2 = 1 := by omega
  have p2 : (2 * k' + 2) % 2 = 0 := by omega
  have p3 : (2 * k' + 3) % 2 = 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with h
    · rw [blockAction_eq (j := 2 * k' + 2) (by omega) (by omega), p2]; rfl
    · rw [blockAction_eq (j := 2 * k' + 3) (by omega) (by omega), p3]; rfl
  · split_ifs with h h'
    · rw [blockAction_eq (j := 2 * k' + 1) (by omega) (by omega), p1]; rfl
    · rw [blockAction_eq (j := 2 * k' + 2) (by omega) (by omega), p2]; rfl
    · rw [blockAction_eq (j := 2 * k' + 3) (by omega) (by omega), p3]; rfl
  · split_ifs with h
    · rw [mod_eq_of_block (j := 2 * k' + 2) (by omega) (by omega)]; omega
    · rw [mod_eq_of_block (j := 2 * k' + 3) (by omega) (by omega)]; omega

-- A filter of the times of a window `[L, L + n)` that is an interval `[lo, hi)`.
private theorem card_filter_Ico_eq {L n lo hi : ℕ} (q : ℕ → Prop) [DecidablePred q]
    (hlo : L ≤ lo) (hhi : hi ≤ L + n) (h : ∀ t, L ≤ t → t < L + n → (q t ↔ lo ≤ t ∧ t < hi)) :
    #{t ∈ Ico L (L + n) | q t} = hi - lo := by
  rw [show {t ∈ Ico L (L + n) | q t} = Ico lo hi from ?_, Nat.card_Ico]
  ext t
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact (h t h1 h2).1 h3
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, by omega⟩, (h t (by omega) (by omega)).2 ⟨h1, h2⟩⟩

/-- **For actions that alternate in blocks of $m \ge 1$ steps and a whole period of $2m$ steps after
the first one, a learner crediting each reward of delay $d \le m$ to the current action sees
$(1 - 2d/m)$ times the true difference, and it sees exactly the true difference when the first $w$
steps of each block, with $d \le w < m$, are left out.** Let the actions alternate in blocks of
$m \ge 1$ steps, starting with action $0$ at time $0$, let $k \ge 1$ and let the window be the
period of the times $2mk, \dots, 2m(k + 1) - 1$. Let $\mu_0$ and $\mu_1$ be the mean rewards, and
let $m_j$ be the credited mean of action $j$ for the frequency over the window of the pairs of the
action $d$ steps earlier and the current action.

1. If $d \le m$, then $m_1 - m_0 = (1 - 2d/m)(\mu_1 - \mu_0)$.
2. If $d \le w < m$ and the window keeps only the times $t$ with $t \bmod m \ge w$, so that the
   left-out steps count neither in the frequencies nor in the means, then
   $m_1 - m_0 = \mu_1 - \mu_0$, and the window keeps $2(m - w)$ of its $2m$ times.

The factor $1 - 2d/m$ is positive for $2d < m$, $0$ for $2d = m$ and negative for $m < 2d \le 2m$;
with a negative factor and $\mu_0 \ne \mu_1$ the two actions appear in the wrong order.

Source: once the frequencies of the pairs over the window are counted, the differences in items 1
and 2 are cases of the omitted-variables bias formula, with the slope of the earlier action on the
current action: J. D. Angrist and J.-S. Pischke, *Mostly Harmless Econometrics: An Empiricist's
Companion*, Princeton University Press, 2009; J. M. Wooldridge, *Introductory Econometrics: A Modern
Approach*, 7th ed., Cengage Learning, 2020. Derived here: the counts of the pairs in a period, the
slopes $1 - 2d/m$ and $1$, and the number $2(m - w)$ of the times kept, with their proofs. -/
theorem blocks {m d k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (μ : Fin 2 → ℝ) :
    (d ≤ m → seenDifference (pairTable (blockAction m) d (Ico (2 * m * k) (2 * m * (k + 1)))) μ =
      (1 - 2 * d / m) * (μ 1 - μ 0)) ∧
    ∀ w : ℕ, d ≤ w → w < m →
      seenDifference (pairTable (blockAction m) d
        {t ∈ Ico (2 * m * k) (2 * m * (k + 1)) | w ≤ t % m}) μ = μ 1 - μ 0 ∧
      #{t ∈ Ico (2 * m * k) (2 * m * (k + 1)) | w ≤ t % m} = 2 * (m - w) := by
  set L := 2 * m * k with hL
  have hL2 : 2 * m * (k + 1) = L + 2 * m := by rw [hL]; ring
  rw [hL2]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  refine ⟨fun hd => ?_, fun w hdw hw => ?_⟩
  · have hc : ∀ (i j : Fin 2) (lo hi : ℕ), L ≤ lo → hi ≤ L + 2 * m →
        (∀ t, L ≤ t → t < L + 2 * m →
          (blockAction m (t - d) = i ∧ blockAction m t = j ↔ lo ≤ t ∧ t < hi)) →
        #{t ∈ Ico L (L + 2 * m) | blockAction m (t - d) = i ∧ blockAction m t = j} = hi - lo :=
      fun i j lo hi hlo hhi h => card_filter_Ico_eq _ hlo hhi h
    have c10 := hc 1 0 L (L + d) le_rfl (by omega) fun t h1 h2 => by
      obtain ⟨e1, e2, -⟩ := block_actions hk hd h1 h2
      rw [e1, e2]; split_ifs <;> simp <;> omega
    have c00 := hc 0 0 (L + d) (L + m) (by omega) (by omega) fun t h1 h2 => by
      obtain ⟨e1, e2, -⟩ := block_actions hk hd h1 h2
      rw [e1, e2]; split_ifs <;> simp <;> omega
    have c01 := hc 0 1 (L + m) (L + m + d) (by omega) (by omega) fun t h1 h2 => by
      obtain ⟨e1, e2, -⟩ := block_actions hk hd h1 h2
      rw [e1, e2]; split_ifs <;> simp <;> omega
    have c11 := hc 1 1 (L + m + d) (L + 2 * m) (by omega) le_rfl fun t h1 h2 => by
      obtain ⟨e1, e2, -⟩ := block_actions hk hd h1 h2
      rw [e1, e2]; split_ifs <;> simp <;> omega
    simp only [seenDifference, creditedMean, pairTable, Fin.sum_univ_two, c10, c00, c01, c11,
      Nat.card_Ico]
    rw [show L + d - L = d by omega, show L + m - (L + d) = m - d by omega,
      show L + m + d - (L + m) = d by omega, show L + 2 * m - (L + m + d) = m - d by omega,
      show L + 2 * m - L = 2 * m by omega]
    push_cast [hd]
    rw [← add_div, ← add_div, show (d : ℝ) + (m - d) = m by ring,
      show (m : ℝ) - d + d = m by ring]
    field_simp
    ring
  · have hc : ∀ (i j : Fin 2) (lo hi : ℕ), L ≤ lo → hi ≤ L + 2 * m →
        (∀ t, L ≤ t → t < L + 2 * m →
          (w ≤ t % m ∧ blockAction m (t - d) = i ∧ blockAction m t = j ↔ lo ≤ t ∧ t < hi)) →
        #{t ∈ {t ∈ Ico L (L + 2 * m) | w ≤ t % m} |
          blockAction m (t - d) = i ∧ blockAction m t = j} = hi - lo :=
      fun i j lo hi hlo hhi h => by
        rw [Finset.filter_filter]
        exact card_filter_Ico_eq _ hlo hhi h
    have hd : d ≤ m := by omega
    have c10 := hc 1 0 L L le_rfl (by omega) fun t h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := block_actions hk hd h1 h2
      rw [e1, e2, e3]; split_ifs <;> simp <;> omega
    have c00 := hc 0 0 (L + w) (L + m) (by omega) (by omega) fun t h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := block_actions hk hd h1 h2
      rw [e1, e2, e3]; split_ifs <;> simp <;> omega
    have c01 := hc 0 1 L L le_rfl (by omega) fun t h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := block_actions hk hd h1 h2
      rw [e1, e2, e3]
      split_ifs <;> simp
      omega
    have c11 := hc 1 1 (L + m + w) (L + 2 * m) (by omega) le_rfl fun t h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := block_actions hk hd h1 h2
      rw [e1, e2, e3]; split_ifs <;> simp <;> omega
    have hwin : #{t ∈ Ico L (L + 2 * m) | w ≤ t % m} = 2 * (m - w) := by
      have hsplit : {t ∈ Ico L (L + 2 * m) | w ≤ t % m} =
          Ico (L + w) (L + m) ∪ Ico (L + m + w) (L + 2 * m) := by
        ext t
        simp only [mem_filter, mem_Ico, mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          obtain ⟨-, -, e3⟩ := block_actions hk hd h1 h2
          rw [e3] at h3
          split_ifs at h3 <;> omega
        · intro h
          have h1 : L ≤ t := by omega
          have h2 : t < L + 2 * m := by omega
          obtain ⟨-, -, e3⟩ := block_actions hk hd h1 h2
          refine ⟨⟨h1, h2⟩, ?_⟩
          rw [e3]
          split_ifs <;> omega
      rw [hsplit, Finset.card_union_of_disjoint, Nat.card_Ico, Nat.card_Ico]
      · omega
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [mem_Ico] at ht1 ht2
        omega
    refine ⟨?_, hwin⟩
    simp only [seenDifference, creditedMean, pairTable, Fin.sum_univ_two, c10, c00, c01, c11,
      hwin]
    rw [show L + m - (L + w) = m - w by omega, show L + 2 * m - (L + m + w) = m - w by omega]
    have hmw : ((m - w : ℕ) : ℝ) ≠ 0 := by
      have : 0 < m - w := by omega
      positivity
    simp only [Nat.sub_self, Nat.cast_zero, zero_div, zero_mul, zero_add, add_zero]
    field_simp

/-- **The symmetric two-action matrix with diagonal $\rho$, a transition matrix for
$0\le\rho\le1$.** For a real $\rho$, the matrix on the actions $\{0, 1\}$ with $\rho$ on the
diagonal and $1 - \rho$ off the diagonal.

Source: for every real $\rho$, this matrix is the sticky kernel ProbabilityTheory.stickyKernel with
the uniform law $(1/2, 1/2)$ and the persistence $2\rho - 1$, written as an explicit matrix. -/
def keepMatrix (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![ρ, 1 - ρ; 1 - ρ, ρ]

/-- **Two-action weights at lag $d$, a joint law for $0\le\rho\le1$ with a uniform start.** For a
real $\rho$ and a delay $d$, the weight $w(i, j) = (K^d)_{ij} / 2$, where $K$ has $\rho$ on the
diagonal and $1 - \rho$ off the diagonal: for $0 \le \rho \le 1$, the law of the action at a time
and the action $d$ steps later for the chain with transition matrix $K$ started from the uniform
law, which it keeps.

Source: introduced here. -/
noncomputable def keepTable (ρ : ℝ) (d : ℕ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => (keepMatrix ρ ^ d) i j / 2

/-- **For the symmetric two-state chain started uniformly with stay probability $\rho\in[0,1]$,
crediting the mean reward of the action $d$ steps earlier to the current action gives $(2\rho-1)^d$
times the true difference.** For a real $\rho$, a delay $d$ and mean rewards $\mu_0, \mu_1$, let
$w(i, j) = (K^d)_{ij} / 2$, where $K$ has $\rho$ on the diagonal and $1 - \rho$ off the diagonal;
for $0 \le \rho \le 1$ this is the law of the action at a time and the action $d$ steps later for
the Markov chain with transition matrix $K$ started from the uniform law, which it keeps. With
$m_j = \sum_i w(i, j) \mu_i / \sum_i w(i, j)$,

$$
m_1 - m_0 = (2 \rho - 1)^d (\mu_1 - \mu_0).
$$

For $0 \le \rho < 1/2$ and odd $d$ the factor is negative. This is a statement on the law of the
pair.

Source: derived here. -/
theorem keeping (ρ : ℝ) (d : ℕ) (μ : Fin 2 → ℝ) :
    seenDifference (keepTable ρ d) μ = (2 * ρ - 1) ^ d * (μ 1 - μ 0) := by
  have hπ : ∑ i, (![1 / 2, 1 / 2] : Fin 2 → ℝ) i = 1 := by norm_num [Fin.sum_univ_two]
  have hK : keepMatrix ρ = ProbabilityTheory.stickyKernel ![1 / 2, 1 / 2] (2 * ρ - 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [keepMatrix, ProbabilityTheory.stickyKernel_apply] <;>
      ring
  have hT : ∀ i j, keepTable ρ d i j =
      ProbabilityTheory.stickyKernel ![1 / 2, 1 / 2] ((2 * ρ - 1) ^ d) i j / 2 := fun i j => by
    rw [keepTable, hK, ProbabilityTheory.stickyKernel_pow hπ]
  simp only [seenDifference, creditedMean, hT, ProbabilityTheory.stickyKernel_apply,
    Fin.sum_univ_two]
  norm_num
  ring

/-- **For a finite mixture over the delay of laws of the earlier and the current action with the
same law of the current action, which gives both actions positive probability, the difference of the
means credited to the current actions is the mean over the delay of the differences for each fixed
delay.** Let $D$ be a finite set of delays with real weights $\nu_d$, $\sum_{d \in D} \nu_d = 1$,
and for each $d \in D$ let $W_d(i, j)$ be real weights on the pairs of the action $d$ steps earlier
and the current action, with $\sum_i W_d(i, j) = c_j$ for every $d \in D$ and every $j$, where $c_0
\ne 0$ and $c_1 \ne 0$. For probabilities, the last condition says that the law of the current
action is the same for every delay, as it is for a random delay independent of the actions, and
gives both actions positive probability. For fixed mean rewards $\mu_0,\mu_1$, write
$\Delta(w)=m_1-m_0$ with $m_j=(\sum_i w(i,j)\mu_i)/(\sum_i w(i,j))$. Then

$$
\Delta\Big(\sum_{d \in D} \nu_d W_d\Big) = \sum_{d \in D} \nu_d \Delta(W_d).
$$

Source: derived here. -/
theorem random_delay (D : Finset ℕ) (ν : ℕ → ℝ) (W : ℕ → Fin 2 → Fin 2 → ℝ) (μ : Fin 2 → ℝ)
    (c : Fin 2 → ℝ) (hν : ∑ d ∈ D, ν d = 1) (hc : ∀ d ∈ D, ∀ j, ∑ i, W d i j = c j)
    (hc0 : c 0 ≠ 0) (hc1 : c 1 ≠ 0) :
    seenDifference (fun i j => ∑ d ∈ D, ν d * W d i j) μ =
      ∑ d ∈ D, ν d * seenDifference (W d) μ := by
  have hmean : ∀ j : Fin 2, c j ≠ 0 →
      creditedMean (fun i j => ∑ d ∈ D, ν d * W d i j) μ j =
        ∑ d ∈ D, ν d * creditedMean (W d) μ j := fun j hj => by
    simp only [creditedMean]
    have hden : ∑ i, ∑ d ∈ D, ν d * W d i j = c j := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun d hd => by rw [hc d hd j], ← Finset.sum_mul, hν, one_mul]
    have e1 : ∑ i, (∑ d ∈ D, ν d * W d i j) * μ i = ∑ d ∈ D, ν d * ∑ i, W d i j * μ i := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hden, e1, Finset.sum_div]
    exact Finset.sum_congr rfl fun d hd => by rw [hc d hd j]; ring
  rw [seenDifference, hmean 1 hc1, hmean 0 hc0, ← Finset.sum_sub_distrib]
  simp only [seenDifference, mul_sub]

end MathlibExt.Probability.Decision.LateCredit
