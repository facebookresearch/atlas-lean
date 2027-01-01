/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy

/-!
# Exploring by starting too high

The simplest way to explore a bandit: start every estimate above the best possible reward, always
play an arm with the greatest estimate, and move the estimate of the played arm towards its reward.
There is no randomness and no confidence bound. How much does it explore, and what does it miss?

Every arm starts at $c$. At the $j$-th play of an arm, counted from $0$, with reward $y$, its
estimate $Q$ becomes $Q + \alpha_j (y - Q)$, and the estimates of the other arms do not change. The
first five statements are about sure rewards $r_a$, with $r^* = \max_a r_a$, and a policy that
plays a greatest estimate, with any rule to break ties.

* `runningEstimate`: the estimates after a history.
* `optimisticStart_pullCount_le`: after $j$ plays the estimate of arm $a$ is
  $r_a + \prod_{i < j} (1 - \alpha_i)(c - r_a)$. An arm is played at most $m$ times when its
  estimate after $m$ plays is below $r^*$ (for $c \ge r^*$ and steps in $[0, 1]$), or at most $r^*$
  (for $c > r^*$ and steps in $[0, 1)$).
* `optimisticStart_pullCount_eventually`: over a long enough horizon the number of plays is exactly
  the least such $m$, when $c > r^*$, the steps lie in $[0, 1)$ and their products
  $\prod_{i < j}(1 - \alpha_i)$ tend to $0$.
* `optimisticStart_constant_step`, `optimisticStart_step_one`, `optimisticStart_average`: for a
  constant step $0 < \alpha < 1$ and $c > r^*$, an arm with $r_a < r^*$ is played at most, and
  eventually exactly, $\lceil \log((c - r_a)/(r^* - r_a)) / \log(1/(1 - \alpha)) \rceil$ times; for
  the step $1$ and $c \ge r^*$ at most once; for averages, in which the start counts as one more
  reward, and $c > r^*$ at most, and eventually exactly, $\lceil (c - r^*)/(r^* - r_a) \rceil$
  times. The regret over any horizon is at most the sum of these numbers times $r^* - r_a$.
* `pessimisticStart_first_arm`: if the start is below the reward of the first arm played, this arm
  is played in every round, for steps in $[0, 1]$ with a positive first step.
* `optimisticStart_stops_early`: with noise, for the step $1$ and the start $2$, an arm that pays
  $0$ or $1$ and is played first is played exactly once in $n \ge 3$ rounds when its first reward
  is $0$, while the other arm pays $1/4$ surely.

**Reading.** With sure rewards and $c > r^*$, the three schedules above bound the number of plays of
each worse arm uniformly in the horizon. Nothing is claimed about regret bounds for random rewards.

## References

* R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction*, second edition, 2018,
  Sections 2.4 to 2.6, pp. 31–35 (not read; unverified).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/-- **Estimates started at a constant.** Let $k$ be a number of arms, $c$ a real number and
$(\alpha_j)_{j \ge 0}$ real numbers, the steps. After a history of $t$ rounds of a bandit with $k$
arms, each round being an arm played and the reward it gave, the estimates of the arms are computed
by the rule: every arm starts at $c$; at the $j$-th play of an arm, counted from $0$, with reward
$y$, its estimate $Q$ becomes $Q + \alpha_j (y - Q)$, and the estimates of the other arms do not
change.

Source: the incremental estimates with an initial value and step sizes of R. S. Sutton and A. G.
Barto, *Reinforcement Learning: An Introduction*, second edition, 2018, Sections 2.4 and 2.5,
equations (2.4) and (2.5), pp. 31–33 (not read; unverified), where the plays are counted from $1$;
an initial value above the rewards, to explore, is their method of optimistic initial values,
Section 2.6, p. 34. -/
noncomputable def runningEstimate (c : ℝ) (α : ℕ → ℝ) : (t : ℕ) → History k t → Fin k → ℝ
  | 0, _, _ => c
  | t + 1, h, a =>
    if (h (Fin.last t)).1 = a then
      runningEstimate c α t (Fin.init h) a + α (pullCount a (Fin.init h)) *
        ((h (Fin.last t)).2 - runningEstimate c α t (Fin.init h) a)
    else runningEstimate c α t (Fin.init h) a

/-! ### Elementary facts -/

-- The estimates after one more round.
private theorem runningEstimate_snoc (c : ℝ) (α : ℕ → ℝ) {t : ℕ} (h : History k t) (b : Fin k)
    (y : ℝ) (a : Fin k) :
    runningEstimate c α (t + 1) (Fin.snoc h (b, y) : History k (t + 1)) a =
      if b = a then runningEstimate c α t h a + α (pullCount a h) * (y - runningEstimate c α t h a)
      else runningEstimate c α t h a := by
  simp only [runningEstimate, Fin.snoc_last, Fin.init_snoc]

-- The pull counts never decrease along a run.
private theorem pullCount_detRun_mono (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)
    (a : Fin k) : Monotone fun n ↦ pullCount a (detRun f x n) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [detRun_succ, pullCount_snoc]
  exact Nat.le_add_right _ _

-- An arm that is played only while it has been played fewer than `M` times is played at most `M`
-- times.
private theorem pullCount_detRun_le_of_lt (f : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)
    (b : Fin k) (M : ℕ)
    (h : ∀ t, f t (detRun f x t) = b → pullCount b (detRun f x t) < M) :
    ∀ n, pullCount b (detRun f x n) ≤ M
  | 0 => by simp [pullCount]
  | n + 1 => by
    rw [detRun_succ, pullCount_snoc]
    by_cases hb : f n (detRun f x n) = b
    · simp only [hb, ↓reduceIte]
      exact h n hb
    · simp only [hb, ↓reduceIte, add_zero]
      exact pullCount_detRun_le_of_lt f x b M h n

-- The products of the factors `1 - α j` decrease with the number of factors.
private theorem prod_antitone {α : ℕ → ℝ} (hα : ∀ j, 0 ≤ α j ∧ α j ≤ 1) :
    Antitone fun m ↦ ∏ j ∈ range m, (1 - α j) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  rw [prod_range_succ]
  have h0 : 0 ≤ ∏ j ∈ range m, (1 - α j) := prod_nonneg fun j _ ↦ by linarith [(hα j).2]
  nlinarith [(hα m).1]

-- The condition on the number of plays for a constant step, as a ceiling.
private theorem cond_const_iff {α ra rs c : ℝ} (hα : 0 < α) (hα1 : α < 1) (hra : ra < rs)
    (hc : rs < c) (m : ℕ) :
    ra + (1 - α) ^ m * (c - ra) ≤ rs ↔
      ⌈Real.log ((c - ra) / (rs - ra)) / Real.log (1 / (1 - α))⌉₊ ≤ m := by
  have hq : 0 < (rs - ra) / (c - ra) := div_pos (by linarith) (by linarith)
  have hl : Real.log (1 - α) < 0 := Real.log_neg (by linarith) (by linarith)
  have hkey : Real.log ((c - ra) / (rs - ra)) / Real.log (1 / (1 - α)) =
      Real.log ((rs - ra) / (c - ra)) / Real.log (1 - α) := by
    rw [← inv_div (rs - ra) (c - ra), Real.log_inv, one_div, Real.log_inv, neg_div_neg_eq]
  rw [Nat.ceil_le, hkey, div_le_iff_of_neg hl, ← Real.log_pow,
    Real.log_le_log_iff (pow_pos (by linarith) m) hq, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

-- The products of the factors of the average.
private theorem prod_average (m : ℕ) :
    ∏ j ∈ range m, (1 - 1 / ((j : ℝ) + 2)) = 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih]
    push_cast
    field_simp
    ring

-- The condition on the number of plays for averages, as a ceiling.
private theorem cond_average_iff {ra rs c : ℝ} (hra : ra < rs) (m : ℕ) :
    ra + 1 / ((m : ℝ) + 1) * (c - ra) ≤ rs ↔ ⌈(c - rs) / (rs - ra)⌉₊ ≤ m := by
  rw [Nat.ceil_le, div_le_iff₀ (by linarith), one_div_mul_eq_div, ← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

-- With the step `1`, the estimate of an arm is its last reward, or the start before its first play.
private theorem runningEstimate_one_detRun (c : ℝ) (f : ∀ t, History k t → Fin k)
    (x : ℕ → Fin k → ℝ) (n : ℕ) (a : Fin k) :
    runningEstimate c (fun _ ↦ 1) n (detRun f x n) a =
      if pullCount a (detRun f x n) = 0 then c else x (pullCount a (detRun f x n) - 1) a := by
  induction n with
  | zero => simp [runningEstimate, pullCount]
  | succ n ih =>
    rw [detRun_succ, runningEstimate_snoc, pullCount_snoc]
    by_cases hb : f n (detRun f x n) = a
    · simp only [hb, ↓reduceIte, one_mul, add_sub_cancel, Nat.add_one_ne_zero,
        Nat.add_sub_cancel]
    · simp only [hb, ↓reduceIte, add_zero, ih]

-- The pull counts of a history of no rounds vanish.
private theorem pullCount_default (a : Fin k) : pullCount a (default : History k 0) = 0 := by
  simp [pullCount]

/-! ### The theorems -/

/-- **With sure rewards and estimates that start at $c$, the estimate of an arm after $j$ plays is
$r_a + \prod_{i < j} (1 - \alpha_i)(c - r_a)$; a policy that plays a greatest estimate plays an arm
at most $m$ times when its estimate after $m$ plays is below $r^*$, if $c \ge r^*$ and the steps lie
in $[0, 1]$, or at most $r^*$, if $c > r^*$ and the steps lie in $[0, 1)$.** Let $k$ arms have sure
rewards: the reward of arm $a$ is always $r_a$. The estimates of the arms are computed from the
history of the rounds played: every arm starts at $c$; at the $j$-th play of an arm, counted from
$0$, with reward $y$, its estimate $Q$ becomes $Q + \alpha_j (y - Q)$, and the estimates of the
other arms do not change. A policy chooses in each round, from the history of the earlier rounds, an
arm whose estimate is greatest, with any rule to break ties; $N_a(n)$ is the number of plays of arm
$a$ in the first $n$ rounds. Let $a^*$ be an arm with $r_{a^*} = r^* = \max_a r_a$. Then:

1. for every policy, every $n$ and every arm $a$, the estimate of $a$ after the first $n$ rounds is
   $r_a + \prod_{i < N_a(n)} (1 - \alpha_i)\,(c - r_a)$;
2. if the policy plays a greatest estimate, $c \ge r^*$, $0 \le \alpha_j \le 1$ for every $j$ and
   $r_a + \prod_{i < m} (1 - \alpha_i)(c - r_a) < r^*$, then $N_a(n) \le m$ for every $n$;
3. if the policy plays a greatest estimate, $c > r^*$, $0 \le \alpha_j < 1$ for every $j$ and
   $r_a + \prod_{i < m} (1 - \alpha_i)(c - r_a) \le r^*$, then $N_a(n) \le m$ for every $n$.

Source: for a constant step, item 1 is the case of sure rewards of the expression of the estimate
with a constant step size as a weighted average of the initial value and the rewards, with weights
that decrease geometrically into the past, in R. S. Sutton and A. G. Barto, *Reinforcement Learning:
An Introduction*, second edition, 2018, equation (2.6), p. 32 (not read; unverified); their Exercise
2.4, p. 33, asks for the weights of general steps. Derived here: item 1 for other steps, items 2 and
3, with their proofs. -/
theorem optimisticStart_pullCount_le (c : ℝ) (α : ℕ → ℝ) (f : ∀ t, History k t → Fin k)
    (r : Fin k → ℝ) :
    (∀ n a, runningEstimate c α n (detRun f (fun _ ↦ r) n) a =
      r a + (∏ j ∈ range (pullCount a (detRun f (fun _ ↦ r) n)), (1 - α j)) * (c - r a)) ∧
    ((∀ t h b, runningEstimate c α t h b ≤ runningEstimate c α t h (f t h)) →
      ∀ a₀, (∀ b, r b ≤ r a₀) → r a₀ ≤ c → (∀ j, 0 ≤ α j ∧ α j ≤ 1) →
      ∀ a m, r a + (∏ j ∈ range m, (1 - α j)) * (c - r a) < r a₀ →
        ∀ n, pullCount a (detRun f (fun _ ↦ r) n) ≤ m) ∧
    ((∀ t h b, runningEstimate c α t h b ≤ runningEstimate c α t h (f t h)) →
      ∀ a₀, (∀ b, r b ≤ r a₀) → r a₀ < c → (∀ j, 0 ≤ α j ∧ α j < 1) →
      ∀ a m, r a + (∏ j ∈ range m, (1 - α j)) * (c - r a) ≤ r a₀ →
        ∀ n, pullCount a (detRun f (fun _ ↦ r) n) ≤ m) := by
  have closed : ∀ n a, runningEstimate c α n (detRun f (fun _ ↦ r) n) a =
      r a + (∏ j ∈ range (pullCount a (detRun f (fun _ ↦ r) n)), (1 - α j)) * (c - r a) := by
    intro n
    induction n with
    | zero => intro a; simp [runningEstimate, pullCount]
    | succ n ih =>
      intro a
      rw [detRun_succ, runningEstimate_snoc, pullCount_snoc]
      by_cases hb : f n (detRun f (fun _ ↦ r) n) = a
      · simp only [hb, ↓reduceIte, ih a, prod_range_succ]
        ring
      · simp only [hb, ↓reduceIte, add_zero, ih a]
  refine ⟨closed, ?_, ?_⟩
  · intro hf a₀ hbest hc hα a m hm n
    refine pullCount_detRun_le_of_lt f _ a m (fun t ht ↦ ?_) n
    by_contra hlt
    have hP := prod_antitone hα (not_lt.1 hlt)
    have hP0 : 0 ≤ ∏ j ∈ range (pullCount a₀ (detRun f (fun _ ↦ r) t)), (1 - α j) :=
      prod_nonneg fun j _ ↦ by linarith [(hα j).2]
    have h1 := hf t (detRun f (fun _ ↦ r) t) a₀
    rw [ht, closed, closed] at h1
    have hra : r a ≤ c := (hbest a).trans hc
    nlinarith
  · intro hf a₀ hbest hc hα a m hm n
    refine pullCount_detRun_le_of_lt f _ a m (fun t ht ↦ ?_) n
    by_contra hlt
    have hP := prod_antitone (fun j ↦ ⟨(hα j).1, (hα j).2.le⟩) (not_lt.1 hlt)
    have hP0 : 0 < ∏ j ∈ range (pullCount a₀ (detRun f (fun _ ↦ r) t)), (1 - α j) :=
      prod_pos fun j _ ↦ by linarith [(hα j).2]
    have h1 := hf t (detRun f (fun _ ↦ r) t) a₀
    rw [ht, closed, closed] at h1
    have hra : r a ≤ c := (hbest a).trans hc.le
    nlinarith

/-- **With sure rewards, a start $c > r^*$, steps $0 \le \alpha_i < 1$ and $\prod_{i < j}(1 -
\alpha_i) \to 0$ as $j \to \infty$, if $m$ is the first play count at which an arm’s estimate is at
most $r^*$, a greedy policy eventually plays it exactly $m$ times in total.** Let $k$ arms have sure
rewards: the reward of arm $a$ is always $r_a$. The estimates of the arms are computed from the
history of the rounds played: every arm starts at $c$; at the $j$-th play of an arm, counted from
$0$, with reward $y$, its estimate $Q$ becomes $Q + \alpha_j (y - Q)$, and the estimates of the
other arms do not change. A policy chooses in each round, from the history of the earlier rounds, an
arm whose estimate is greatest, with any rule to break ties; $N_a(n)$ is the number of plays of arm
$a$ in the first $n$ rounds. Let $a^*$ be an arm with $r_{a^*} = r^* = \max_a r_a$. Let the policy
play a greatest estimate, let $c > r^*$, let $0 \le \alpha_j < 1$ for every $j$ with $\prod_{i < j}
(1 - \alpha_i) \to 0$ as $j \to \infty$, and let $m$ be such that $r_a + \prod_{i < m} (1 -
\alpha_i)(c - r_a) \le r^*$ while $r_a + \prod_{i < j} (1 - \alpha_i)(c - r_a) > r^*$ for every $j <
m$. Then there is $n_0$ with $N_a(n) = m$ for every $n \ge n_0$.

Source: derived here. -/
theorem optimisticStart_pullCount_eventually (c : ℝ) (α : ℕ → ℝ) (f : ∀ t, History k t → Fin k)
    (r : Fin k → ℝ) (hf : ∀ t h b, runningEstimate c α t h b ≤ runningEstimate c α t h (f t h))
    (a₀ : Fin k) (hbest : ∀ b, r b ≤ r a₀) (hc : r a₀ < c) (hα : ∀ j, 0 ≤ α j ∧ α j < 1)
    (hα0 : Tendsto (fun j ↦ ∏ q ∈ range j, (1 - α q)) atTop (𝓝 0)) (a : Fin k) (m : ℕ)
    (hm : r a + (∏ j ∈ range m, (1 - α j)) * (c - r a) ≤ r a₀)
    (hlt : ∀ j < m, r a₀ < r a + (∏ q ∈ range j, (1 - α q)) * (c - r a)) :
    ∃ n₀, ∀ n, n₀ ≤ n → pullCount a (detRun f (fun _ ↦ r) n) = m := by
  obtain ⟨closed, -, upper⟩ := optimisticStart_pullCount_le c α f r
  have hα' : ∀ j, 0 ≤ α j ∧ α j ≤ 1 := fun j ↦ ⟨(hα j).1, (hα j).2.le⟩
  -- `m ≥ 1`, since the start is above the best reward
  have hm1 : 1 ≤ m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this, prod_range_zero, one_mul] at hm
    linarith
  -- while the arm has been played fewer than `m` times, its estimate is at least `v > r a₀`
  set v := r a + (∏ q ∈ range (m - 1), (1 - α q)) * (c - r a) with hv
  have hv0 : r a₀ < v := hlt (m - 1) (by omega)
  have hra : r a < c := lt_of_le_of_lt (hbest a) hc
  have hest : ∀ t, pullCount a (detRun f (fun _ ↦ r) t) < m →
      v ≤ runningEstimate c α t (detRun f (fun _ ↦ r) t) a := fun t ht ↦ by
    rw [closed, hv]
    have := prod_antitone hα' (show pullCount a (detRun f (fun _ ↦ r) t) ≤ m - 1 by omega)
    nlinarith
  -- every arm has an estimate below `v` after enough plays
  have hM : ∀ b, ∃ M : ℕ, ∀ j, M ≤ j → r b + (∏ q ∈ range j, (1 - α q)) * (c - r b) < v := by
    intro b
    have hrb : r b < c := lt_of_le_of_lt (hbest b) hc
    have hpos : 0 < (v - r b) / (c - r b) := div_pos (by linarith [hbest b]) (by linarith)
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hα0.eventually (gt_mem_nhds hpos))
    refine ⟨M, fun j hj ↦ ?_⟩
    have := hM j hj
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  choose M hM using hM
  -- the arm reaches `m` plays
  have hreach : ∃ n₀, m ≤ pullCount a (detRun f (fun _ ↦ r) n₀) := by
    by_contra hno
    push Not at hno
    -- every other arm is played at most `M b` times
    have hb : ∀ n b, b ≠ a → pullCount b (detRun f (fun _ ↦ r) n) ≤ M b := by
      intro n b hba
      refine pullCount_detRun_le_of_lt f _ b (M b) (fun t ht ↦ ?_) n
      by_contra hge
      have h1 := hf t (detRun f (fun _ ↦ r) t) a
      rw [ht, closed t b] at h1
      have h2 := hM b _ (not_lt.1 hge)
      linarith [hest t (hno t)]
    set n := m + ∑ b, M b + 1
    have hsum := sum_pullCount (detRun f (fun _ ↦ r) n)
    have hle : ∑ b, pullCount b (detRun f (fun _ ↦ r) n) ≤ ∑ b, (if b = a then m else M b) :=
      sum_le_sum fun b _ ↦ by
        by_cases hba : b = a
        · simp only [hba, ↓reduceIte]
          exact (hno n).le
        · simp only [hba, ↓reduceIte]
          exact hb n b hba
    have hle2 : ∑ b, (if b = a then m else M b) ≤ ∑ b, ((if b = a then m else 0) + M b) :=
      sum_le_sum fun b _ ↦ by split_ifs <;> omega
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at hle2
    omega
  obtain ⟨n₀, hn₀⟩ := hreach
  refine ⟨n₀, fun n hn ↦ le_antisymm (upper hf a₀ hbest hc hα a m hm n) ?_⟩
  exact hn₀.trans (pullCount_detRun_mono f _ a hn)

/-- **With sure rewards, a start $c > r^*$ and a constant step $0 < \alpha < 1$, a policy that plays
a greatest estimate plays an arm with $r_a < r^*$ at most $\lceil \log((c - r_a)/(r^* - r_a)) /
\log(1/(1 - \alpha)) \rceil$ times, and exactly that many times over a long enough horizon, so its
regret over $n$ rounds is at most the sum of these numbers times $r^* - r_a$.** Let $k$ arms have
sure rewards: the reward of arm $a$ is always $r_a$. The estimates of the arms are computed from the
history of the rounds played: every arm starts at $c$; at the $j$-th play of an arm, counted from
$0$, with reward $y$, its estimate $Q$ becomes $Q + \alpha_j (y - Q)$, and the estimates of the
other arms do not change. A policy chooses in each round, from the history of the earlier rounds, an
arm whose estimate is greatest, with any rule to break ties; $N_a(n)$ is the number of plays of arm
$a$ in the first $n$ rounds. Let $a^*$ be an arm with $r_{a^*} = r^* = \max_a r_a$. Let every step
be $\alpha$, with $0 < \alpha < 1$, let the policy play a greatest estimate and let $c > r^*$. For
$r_a < r^*$ write $m_a = \lceil \log((c - r_a)/(r^* - r_a)) / \log(1/(1 - \alpha)) \rceil$; set
$m_a = 0$ for best arms in the regret sum. Then:

1. for every arm $a$ with $r_a < r^*$, $N_a(n) \le m_a$ for every $n$, and there is $n_0$ with
   $N_a(n) = m_a$ for every $n \ge n_0$;
2. for every $n$, the regret $\sum_a N_a(n)(r^* - r_a)$ is at most $\sum_a m_a (r^* - r_a)$.

Source: derived here. -/
theorem optimisticStart_constant_step (c α : ℝ) (f : ∀ t, History k t → Fin k) (r : Fin k → ℝ)
    (hf : ∀ t h b, runningEstimate c (fun _ ↦ α) t h b ≤
      runningEstimate c (fun _ ↦ α) t h (f t h))
    (a₀ : Fin k) (hbest : ∀ b, r b ≤ r a₀) (hc : r a₀ < c) (hα : 0 < α) (hα1 : α < 1) :
    (∀ a, r a < r a₀ →
      (∀ n, pullCount a (detRun f (fun _ ↦ r) n) ≤
        ⌈Real.log ((c - r a) / (r a₀ - r a)) / Real.log (1 / (1 - α))⌉₊) ∧
      ∃ n₀, ∀ n, n₀ ≤ n → pullCount a (detRun f (fun _ ↦ r) n) =
        ⌈Real.log ((c - r a) / (r a₀ - r a)) / Real.log (1 / (1 - α))⌉₊) ∧
    ∀ n, ∑ a, (pullCount a (detRun f (fun _ ↦ r) n) : ℝ) * (r a₀ - r a) ≤
      ∑ a, (⌈Real.log ((c - r a) / (r a₀ - r a)) / Real.log (1 / (1 - α))⌉₊ : ℝ) *
        (r a₀ - r a) := by
  obtain ⟨-, -, upper⟩ := optimisticStart_pullCount_le c (fun _ ↦ α) f r
  have hprod : ∀ m, ∏ _j ∈ range m, (1 - α) = (1 - α) ^ m := fun m ↦ by
    rw [prod_const, card_range]
  have hα' : ∀ j : ℕ, 0 ≤ (fun _ ↦ α) j ∧ (fun _ ↦ α) j < 1 := fun _ ↦ ⟨hα.le, hα1⟩
  have each : ∀ a, r a < r a₀ →
      (∀ n, pullCount a (detRun f (fun _ ↦ r) n) ≤
        ⌈Real.log ((c - r a) / (r a₀ - r a)) / Real.log (1 / (1 - α))⌉₊) ∧
      ∃ n₀, ∀ n, n₀ ≤ n → pullCount a (detRun f (fun _ ↦ r) n) =
        ⌈Real.log ((c - r a) / (r a₀ - r a)) / Real.log (1 / (1 - α))⌉₊ := by
    intro a ha
    have hcond := (cond_const_iff hα hα1 ha hc _).2 le_rfl
    refine ⟨upper hf a₀ hbest hc hα' a _ (by rwa [hprod]), ?_⟩
    refine optimisticStart_pullCount_eventually c (fun _ ↦ α) f r hf a₀ hbest hc hα' ?_ a _
      (by rwa [hprod]) fun j hj ↦ ?_
    · simp only [hprod]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    · rw [hprod]
      exact not_le.1 fun h ↦ (not_le.2 hj) ((cond_const_iff hα hα1 ha hc j).1 h)
  refine ⟨each, fun n ↦ sum_le_sum fun a _ ↦ ?_⟩
  rcases (hbest a).lt_or_eq with ha | ha
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (each a ha).1 n) (by linarith)
  · rw [ha, sub_self, mul_zero, mul_zero]

/-- **With sure rewards, a start $c \ge r^*$ and the step $1$, a policy that plays a greatest
estimate plays an arm with $r_a < r^*$ at most once, so its regret over $n$ rounds is at most
$\sum_a (r^* - r_a)$.** Let $k$ arms have sure rewards: the reward of arm $a$ is always $r_a$. The
estimates of the arms are computed from the history of the rounds played: every arm starts at $c$;
at the $j$-th play of an arm, counted from $0$, with reward $y$, its estimate $Q$ becomes
$Q + \alpha_j (y - Q)$, and the estimates of the other arms do not change. A policy chooses in each
round, from the history of the earlier rounds, an arm whose estimate is greatest, with any rule to
break ties; $N_a(n)$ is the number of plays of arm $a$ in the first $n$ rounds. Let $a^*$ be an arm
with $r_{a^*} = r^* = \max_a r_a$. Let every step be $1$, so that the estimate of a played arm is
its last reward, let the policy play a greatest estimate and let $c \ge r^*$. Then:

1. for every arm $a$ with $r_a < r^*$, $N_a(n) \le 1$ for every $n$;
2. for every $n$, the regret $\sum_a N_a(n)(r^* - r_a)$ is at most $\sum_a (r^* - r_a)$.

Source: derived here. -/
theorem optimisticStart_step_one (c : ℝ) (f : ∀ t, History k t → Fin k) (r : Fin k → ℝ)
    (hf : ∀ t h b, runningEstimate c (fun _ ↦ 1) t h b ≤
      runningEstimate c (fun _ ↦ 1) t h (f t h))
    (a₀ : Fin k) (hbest : ∀ b, r b ≤ r a₀) (hc : r a₀ ≤ c) :
    (∀ a, r a < r a₀ → ∀ n, pullCount a (detRun f (fun _ ↦ r) n) ≤ 1) ∧
    ∀ n, ∑ a, (pullCount a (detRun f (fun _ ↦ r) n) : ℝ) * (r a₀ - r a) ≤ ∑ a, (r a₀ - r a) := by
  obtain ⟨-, lower, -⟩ := optimisticStart_pullCount_le c (fun _ ↦ 1) f r
  have each : ∀ a, r a < r a₀ → ∀ n, pullCount a (detRun f (fun _ ↦ r) n) ≤ 1 :=
    fun a ha ↦ lower hf a₀ hbest hc (fun _ ↦ ⟨zero_le_one, le_rfl⟩) a 1 (by simpa using ha)
  refine ⟨each, fun n ↦ sum_le_sum fun a _ ↦ ?_⟩
  rcases (hbest a).lt_or_eq with ha | ha
  · have := each a ha n
    calc (pullCount a (detRun f (fun _ ↦ r) n) : ℝ) * (r a₀ - r a) ≤ 1 * (r a₀ - r a) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by linarith)
      _ = r a₀ - r a := one_mul _
  · rw [ha, sub_self, mul_zero]

/-- **With sure rewards, a start $c > r^*$ and averages, in which the start counts as one more
reward, a policy that plays a greatest estimate plays an arm with $r_a < r^*$ at most $\lceil (c -
r^*)/(r^* - r_a) \rceil$ times, and exactly that many times over a long enough horizon, so its
regret over $n$ rounds is at most the sum of these numbers times $r^* - r_a$.** Let $k$ arms have
sure rewards: the reward of arm $a$ is always $r_a$. The estimates of the arms are computed from the
history of the rounds played: every arm starts at $c$; at the $j$-th play of an arm, counted from
$0$, with reward $y$, its estimate $Q$ becomes $Q + \alpha_j (y - Q)$, and the estimates of the
other arms do not change. A policy chooses in each round, from the history of the earlier rounds, an
arm whose estimate is greatest, with any rule to break ties; $N_a(n)$ is the number of plays of arm
$a$ in the first $n$ rounds. Let $a^*$ be an arm with $r_{a^*} = r^* = \max_a r_a$. Let the steps be
$\alpha_j = 1/(j + 2)$, let the policy play a greatest estimate and let $c > r^*$. For $r_a < r^*$
write $m_a = \lceil (c - r^*)/(r^* - r_a) \rceil$; set $m_a = 0$ for best arms in the regret sum.
Then:

1. for every $n$ and every arm $a$, the estimate of $a$ after the first $n$ rounds is
   $(c + N_a(n)\, r_a)/(N_a(n) + 1)$;
2. for every arm $a$ with $r_a < r^*$, $N_a(n) \le m_a$ for every $n$, and there is $n_0$ with
   $N_a(n) = m_a$ for every $n \ge n_0$;
3. for every $n$, the regret $\sum_a N_a(n)(r^* - r_a)$ is at most $\sum_a m_a (r^* - r_a)$.

Source: Item 1 is the incremental sample average of R. S. Sutton and A. G. Barto, *Reinforcement
Learning: An Introduction*, second edition, 2018, Section 2.4, p. 31 (not read; unverified), applied
with the start counted as the first observation. Derived here: items 2 and 3. -/
theorem optimisticStart_average (c : ℝ) (f : ∀ t, History k t → Fin k) (r : Fin k → ℝ)
    (hf : ∀ t h b, runningEstimate c (fun j ↦ 1 / ((j : ℝ) + 2)) t h b ≤
      runningEstimate c (fun j ↦ 1 / ((j : ℝ) + 2)) t h (f t h))
    (a₀ : Fin k) (hbest : ∀ b, r b ≤ r a₀) (hc : r a₀ < c) :
    (∀ n a, runningEstimate c (fun j ↦ 1 / ((j : ℝ) + 2)) n (detRun f (fun _ ↦ r) n) a =
      (c + pullCount a (detRun f (fun _ ↦ r) n) * r a) /
        (pullCount a (detRun f (fun _ ↦ r) n) + 1)) ∧
    (∀ a, r a < r a₀ →
      (∀ n, pullCount a (detRun f (fun _ ↦ r) n) ≤ ⌈(c - r a₀) / (r a₀ - r a)⌉₊) ∧
      ∃ n₀, ∀ n, n₀ ≤ n → pullCount a (detRun f (fun _ ↦ r) n) = ⌈(c - r a₀) / (r a₀ - r a)⌉₊) ∧
    ∀ n, ∑ a, (pullCount a (detRun f (fun _ ↦ r) n) : ℝ) * (r a₀ - r a) ≤
      ∑ a, (⌈(c - r a₀) / (r a₀ - r a)⌉₊ : ℝ) * (r a₀ - r a) := by
  obtain ⟨closed, -, upper⟩ := optimisticStart_pullCount_le c (fun j ↦ 1 / ((j : ℝ) + 2)) f r
  have hα' : ∀ j : ℕ, 0 ≤ 1 / ((j : ℝ) + 2) ∧ 1 / ((j : ℝ) + 2) < 1 := fun j ↦
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [j.cast_nonneg (α := ℝ)]⟩
  have each : ∀ a, r a < r a₀ →
      (∀ n, pullCount a (detRun f (fun _ ↦ r) n) ≤ ⌈(c - r a₀) / (r a₀ - r a)⌉₊) ∧
      ∃ n₀, ∀ n, n₀ ≤ n → pullCount a (detRun f (fun _ ↦ r) n) =
        ⌈(c - r a₀) / (r a₀ - r a)⌉₊ := by
    intro a ha
    have hcond := (cond_average_iff (c := c) ha _).2 le_rfl
    refine ⟨upper hf a₀ hbest hc hα' a _ (by rwa [prod_average]), ?_⟩
    refine optimisticStart_pullCount_eventually c _ f r hf a₀ hbest hc hα' ?_ a _
      (by rwa [prod_average]) fun j hj ↦ ?_
    · simp only [prod_average]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · rw [prod_average]
      exact not_le.1 fun h ↦ (not_le.2 hj) ((cond_average_iff ha j).1 h)
  refine ⟨fun n a ↦ ?_, each, fun n ↦ sum_le_sum fun a _ ↦ ?_⟩
  · rw [closed, prod_average]
    field_simp
    ring
  · rcases (hbest a).lt_or_eq with ha | ha
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (each a ha).1 n) (by linarith)
    · rw [ha, sub_self, mul_zero, mul_zero]

/-- **With sure rewards and a start below the reward of the first arm played, whatever the other
rewards, a policy that plays a greatest estimate plays that arm in every round, when the steps lie
in $[0, 1]$ and the first step is positive.** Let $k$ arms have sure rewards: the reward of arm $a$
is always $r_a$. The estimates of the arms are computed from the history of the rounds played: every
arm starts at $c$; at the $j$-th play of an arm, counted from $0$, with reward $y$, its estimate $Q$
becomes $Q + \alpha_j (y - Q)$, and the estimates of the other arms do not change. A policy chooses
in each round, from the history of the earlier rounds, an arm whose estimate is greatest, with any
rule to break ties; $N_a(n)$ is the number of plays of arm $a$ in the first $n$ rounds, and $a_1$ is
the arm played in the first round. Let $0 \le \alpha_j \le 1$ for every $j$, $\alpha_0 > 0$ and
$c < r_{a_1}$. Then:

1. the policy plays $a_1$ in every round;
2. for every arm $a_0$ and every $n$, $\sum_a N_a(n)(r_{a_0} - r_a) = n (r_{a_0} - r_{a_1})$; for a
   best arm $a_0$ this is the regret over $n$ rounds.

Source: derived here. -/
theorem pessimisticStart_first_arm (c : ℝ) (α : ℕ → ℝ) (f : ∀ t, History k t → Fin k)
    (r : Fin k → ℝ) (hf : ∀ t h b, runningEstimate c α t h b ≤ runningEstimate c α t h (f t h))
    (hα : ∀ j, 0 ≤ α j ∧ α j ≤ 1) (hα0 : 0 < α 0) (hc : c < r (f 0 default)) :
    (∀ t, f t (detRun f (fun _ ↦ r) t) = f 0 default) ∧
    ∀ a₀ n, ∑ a, (pullCount a (detRun f (fun _ ↦ r) n) : ℝ) * (r a₀ - r a) =
      n * (r a₀ - r (f 0 default)) := by
  obtain ⟨closed, -, -⟩ := optimisticStart_pullCount_le c α f r
  set a₁ := f 0 default with ha₁
  -- while only the first arm has been played, the counts are those of the first arm
  have counts : ∀ t, (∀ s < t, f s (detRun f (fun _ ↦ r) s) = a₁) →
      ∀ b, pullCount b (detRun f (fun _ ↦ r) t) = if b = a₁ then t else 0 := by
    intro t
    induction t with
    | zero => intro _ b; simp [detRun, pullCount_default]
    | succ t ih =>
      intro h b
      rw [detRun_succ, pullCount_snoc, ih (fun s hs ↦ h s (by omega)) b, h t (by omega)]
      by_cases hb : b = a₁
      · simp only [hb, ↓reduceIte]
      · simp only [hb, ↓reduceIte, Ne.symm hb, add_zero]
  have plays : ∀ t, f t (detRun f (fun _ ↦ r) t) = a₁ := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rfl
      · by_contra hne
        have hcnt := counts t ih
        have h1 := hf t (detRun f (fun _ ↦ r) t) a₁
        rw [closed, closed, hcnt, hcnt] at h1
        simp only [hne, ↓reduceIte, prod_range_zero, one_mul] at h1
        have hP : ∏ j ∈ range t, (1 - α j) ≤ ∏ j ∈ range 1, (1 - α j) := prod_antitone hα ht
        rw [prod_range_one] at hP
        have hP0 : 0 ≤ ∏ j ∈ range t, (1 - α j) := prod_nonneg fun j _ ↦ by linarith [(hα j).2]
        nlinarith
  refine ⟨plays, fun a₀ n ↦ ?_⟩
  have hcnt := counts n fun s _ ↦ plays s
  simp only [hcnt, Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]

/-- **With two arms, step $1$ and start $2$, if arm $0$ pays $0$ or $1$, arm $1$ pays $1/4$ surely
and a greedy policy plays arm $0$ first, then in $n \ge 3$ rounds it plays arm $0$ exactly once if
and only if its first reward is $0$.** Let two arms, $0$ and $1$, have rewards given by stacks: the
$m$-th reward of arm $a$, counted from $0$, is $x_m(a)$, and a policy reads each arm's stack in
order. The estimates of the arms are computed from the history with the start $2$ and the step $1$:
every arm starts at $2$, and the estimate of a played arm becomes its last reward. A policy chooses
in each round, from the history of the earlier rounds, an arm whose estimate is greatest, with any
rule to break ties, and chooses arm $0$ in the first round. Then:

1. for all stacks with $x_m(0) \in \{0, 1\}$ and $x_m(1) = 1/4$ for every $m$, and every $n \ge 3$,
   arm $0$ is played exactly once in the first $n$ rounds exactly when $x_0(0) = 0$;
2. for every measure $P$ on a measurable space $\Omega$ and any family of stacks $X$ on $\Omega$
   with $X_m(0) \in \{0, 1\}$ and $X_m(1) = 1/4$ everywhere, if $P(X_0(0) = 0) = 1/4$, then for
   every $n \ge 3$ the set on which arm $0$ is played exactly once in the first $n$ rounds has
   measure $1/4$.

Source: derived here. -/
theorem optimisticStart_stops_early {Ω : Type*} [MeasurableSpace Ω]
    (f : ∀ t, History 2 t → Fin 2)
    (hf : ∀ t h b, runningEstimate 2 (fun _ ↦ 1) t h b ≤
      runningEstimate 2 (fun _ ↦ 1) t h (f t h)) (hf0 : f 0 default = 0) :
    (∀ x : ℕ → Fin 2 → ℝ, (∀ m, x m 0 = 0 ∨ x m 0 = 1) → (∀ m, x m 1 = 1 / 4) →
      ∀ n, 3 ≤ n → (pullCount 0 (detRun f x n) = 1 ↔ x 0 0 = 0)) ∧
    ∀ (P : Measure Ω) (X : Ω → ℕ → Fin 2 → ℝ), (∀ ω m, X ω m 0 = 0 ∨ X ω m 0 = 1) →
      (∀ ω m, X ω m 1 = 1 / 4) → P.real {ω | X ω 0 0 = 0} = 1 / 4 →
      ∀ n, 3 ≤ n → P.real {ω | pullCount 0 (detRun f (X ω) n) = 1} = 1 / 4 := by
  have two : ∀ q : Fin 2, q = 0 ∨ q = 1 := by decide
  have det : ∀ x : ℕ → Fin 2 → ℝ, (∀ m, x m 0 = 0 ∨ x m 0 = 1) → (∀ m, x m 1 = 1 / 4) →
      ∀ n, 3 ≤ n → (pullCount 0 (detRun f x n) = 1 ↔ x 0 0 = 0) := by
    intro x hx0 hx1 n hn
    have est := runningEstimate_one_detRun 2 f x
    -- the first round plays arm `0`
    have c1 : ∀ b, pullCount b (detRun f x 1) = if b = 0 then 1 else 0 := by
      intro b
      rw [detRun_succ, pullCount_snoc, Subsingleton.elim (detRun f x 0) default, hf0]
      rcases two b with rfl | rfl <;> simp [pullCount]
    -- the second round plays arm `1`
    have p1 : f 1 (detRun f x 1) = 1 := by
      rcases two (f 1 (detRun f x 1)) with h | h
      · have h1 := hf 1 (detRun f x 1) 1
        rw [h, est, est, c1, c1] at h1
        simp only [one_ne_zero, ↓reduceIte, Nat.sub_self] at h1
        rcases hx0 0 with h0 | h0 <;> linarith
      · exact h
    have c2 : ∀ b, pullCount b (detRun f x 2) = 1 := by
      intro b
      rw [detRun_succ, pullCount_snoc, c1, p1]
      rcases two b with rfl | rfl <;> simp
    constructor
    · intro h
      rcases hx0 0 with h0 | h0
      · exact h0
      -- with a first reward `1`, the third round plays arm `0` again
      · exfalso
        have p2 : f 2 (detRun f x 2) = 0 := by
          rcases two (f 2 (detRun f x 2)) with h' | h'
          · exact h'
          · have h1 := hf 2 (detRun f x 2) 0
            rw [h', est, est, c2, c2] at h1
            simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, hx1, h0] at h1
            norm_num at h1
        have c3 : pullCount 0 (detRun f x 3) = 2 := by
          rw [detRun_succ, pullCount_snoc, c2, p2]
          simp
        have := pullCount_detRun_mono f x 0 hn
        simp only at this
        omega
    · intro h0
      -- with a first reward `0`, arm `0` is never played again
      have stay : ∀ t, 1 ≤ t → pullCount 0 (detRun f x t) = 1 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => rw [c1]; simp
        | succ t ht ih =>
          rw [detRun_succ, pullCount_snoc, ih]
          rcases two (f t (detRun f x t)) with h' | h'
          · exfalso
            have h1 := hf t (detRun f x t) 1
            rw [h', est, est, ih] at h1
            simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, h0] at h1
            split_ifs at h1 with hc
            · norm_num at h1
            · rw [hx1] at h1
              norm_num at h1
          · simp [h']
      exact stay n (by omega)
  refine ⟨det, fun P X hX0 hX1 hP n hn ↦ ?_⟩
  have hset : {ω | pullCount 0 (detRun f (X ω) n) = 1} = {ω | X ω 0 0 = 0} := by
    ext ω
    exact det (X ω) (hX0 ω) (hX1 ω) n hn
  rw [hset, hP]

end Cslib.MachineLearning.Bandit
