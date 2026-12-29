/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ETC.Concentration
public import CSLibExt.MachineLearning.Bandit.RegretDecomposition
public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy

/-! # Exploring on a fixed schedule

The simplest bandit policy explores on a schedule fixed in advance and otherwise plays the arm that
looks best. A schedule is a nondecreasing `m : ℕ → ℕ`. In round `t` (counted from `1`), if some arm
has been explored fewer than `m(t)` times, the policy explores the least arm with the fewest
explorations; otherwise it plays the least arm at which the mean of its first `m(t)` rewards is
largest (`scheduleArm`, `schedule`). The later rewards are ignored: at such a round every arm has
at least `m(t)` rewards, and its first `m(t)` rewards are used, whatever the rounds that produced
them. The schedule does not react to the rewards: the exploration rounds and their arms are fixed
in advance (`exploreCounts`).

The setting is the stochastic bandit: `k ≥ 1` arms with reward laws `P_i` and
means `μ_i`, rewards that are `1`-subgaussian (the centred reward `X - μ_i`, `X ∼ P_i`, has
`E e^{λ(X - μ_i)} ≤ e^{λ²/2}` for every real `λ`, as for rewards in `[0, 1]`), the best mean `μ*`,
the gaps `Δ_i = μ* - μ_i` and the regret `R_n = n μ* - E[X_1 + ⋯ + X_n]`, the expectation being over
the rewards drawn as the policy plays.

* `regret_schedule_le`: for every nondecreasing schedule `m` and every `n`,
  `R_n ≤ ∑_i Δ_i (m(n) + ∑_{t ≤ n} e^{-m(t) Δ_i² / 4})`: the cost of `m(n)` explorations of every
  arm plus a bound on the cost of the wrong exploitations.
* `regret_schedule_log_le`: if `δ > 0` is at most every positive gap, the schedule
  `m(t) = ⌈(8/δ²) log t⌉` gives `R_n ≤ ∑_i Δ_i ((8/δ²) log n + 3)`, at most of the order of
  `log n`; without a lower bound of the gaps, `m(t) = ⌈(log t)²⌉` gives
  `R_n ≤ ∑_i Δ_i ((log n)² + 1 + 2 e^{4/Δ_i²})`, at most of the order of `(log n)²`, an arm with
  `Δ_i = 0` contributing `0`.

At an exploitation round `t` the numbers of rewards used are the deterministic `m(t)`; on the
reward stacks they are the first `m(t)` entries of each stack, so the exploitation of a worse arm
`i` needs the mean of `m(t)` entries of its stack to be at least that of a best arm, which has
probability at most `e^{-m(t) Δ_i² / 4}`. An arm is explored at most `m(n)` times in `n` rounds.

## References

* S. Vakili, K. Liu and Q. Zhao, *Deterministic Sequencing of Exploration and Exploitation for
  Multi-Armed Bandit Problems*, IEEE Journal of Selected Topics in Signal Processing 7, 2013 (not
  read; unverified), for exploration on a deterministic schedule and its regret.
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
  Cslib.MachineLearning.UCB

namespace Cslib.MachineLearning.Bandit.ExplorationSchedule

variable {k : ℕ}

/-! ### The least maximizing arm -/

/-- **Least maximizer over the arms.** For $k \ge 1$ arms numbered $1, \dots, k$ and real values
$v_1, \dots, v_k$, the least maximizer is the least arm $i$ with $v_i = \max_j v_j$.

Source: introduced here. -/
noncomputable def leastMax [NeZero k] (v : Fin k → ℝ) : Fin k :=
  ((List.finRange k).argmax v).getD 0

-- The least maximizing arm maximizes `v`.
private theorem le_leastMax [NeZero k] (v : Fin k → ℝ) (a : Fin k) : v a ≤ v (leastMax v) := by
  obtain ⟨c, hc⟩ : ∃ c, (List.finRange k).argmax v = some c := by
    refine Option.ne_none_iff_exists'.mp fun h' ↦ ?_
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
    exact NeZero.ne k h'
  rw [leastMax, hc, Option.getD_some]
  exact (List.argmax_eq_some_iff.mp hc).2.1 a (List.mem_finRange a)

-- The least maximizing arm is `j` exactly when `v` is largest at `j` and at no smaller arm.
private theorem leastMax_eq_iff [NeZero k] (v : Fin k → ℝ) (j : Fin k) :
    leastMax v = j ↔ (∀ a, v a ≤ v j) ∧ ∀ a, v j ≤ v a → j ≤ a := by
  obtain ⟨c, hc⟩ : ∃ c, (List.finRange k).argmax v = some c := by
    refine Option.ne_none_iff_exists'.mp fun h' ↦ ?_
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
    exact NeZero.ne k h'
  rw [leastMax, hc, Option.getD_some]
  constructor
  · rintro rfl
    obtain ⟨-, h1, h2⟩ := List.argmax_eq_some_iff.mp hc
    refine ⟨fun a ↦ h1 a (List.mem_finRange a), fun a ha ↦ ?_⟩
    have := h2 a (List.mem_finRange a) ha
    rwa [List.idxOf_finRange, List.idxOf_finRange] at this
  · rintro ⟨h1, h2⟩
    have := List.argmax_eq_some_iff.mpr ⟨List.mem_finRange j, fun a _ ↦ h1 a,
      fun a _ ha ↦ by rw [List.idxOf_finRange, List.idxOf_finRange]; exact h2 a ha⟩
    rw [hc] at this
    exact Option.some_injective _ this

-- The least maximizing arm is a measurable function of `v`.
private theorem measurable_leastMax [NeZero k] : Measurable (leastMax (k := k)) := by
  refine measurable_to_countable' fun j ↦ ?_
  have hset : leastMax ⁻¹' {j} = {v : Fin k → ℝ | (∀ a, v a ≤ v j) ∧ ∀ a, v j ≤ v a → j ≤ a} := by
    ext v
    exact leastMax_eq_iff v j
  rw [hset]
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_pi_apply a) (measurable_pi_apply j))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply a))

/-! ### The policy -/

/-- **Exploration counts of a fixed exploration schedule.** Let $k \ge 1$ arms be numbered $1,
\dots, k$ and let $m : \mathbb{N} \to \mathbb{N}$ be a schedule. The exploration counts $E_t(i)$
after $t$ rounds are $E_0(i) = 0$ and, in round $t + 1$, if $E_t(i) < m(t + 1)$ for some arm $i$,
the count of the least arm with the fewest explorations goes up by $1$; otherwise the counts do not
change. The counts do not depend on the rewards.

Source: introduced here. -/
noncomputable def exploreCounts [NeZero k] (m : ℕ → ℕ) : ℕ → Fin k → ℕ
  | 0 => fun _ ↦ 0
  | t + 1 =>
    if ∃ a : Fin k, exploreCounts m t a < m (t + 1) then
      fun a ↦ exploreCounts m t a +
        if a = leastMax (fun b ↦ -(exploreCounts m t b : ℝ)) then 1 else 0
    else exploreCounts m t

/-- **Arm chosen by a fixed exploration schedule.** Let $k \ge 1$ arms be numbered $1, \dots, k$ and
let $m : \mathbb{N} \to \mathbb{N}$ be a schedule. The exploration counts $E_t(i)$ after $t$ rounds
are $E_0(i) = 0$ and, in round $t + 1$, if $E_t(i) < m(t + 1)$ for some arm $i$, the count of the
least arm with the fewest explorations goes up by $1$; otherwise the counts do not change. After a
history $h$ of $t$ rounds, the arm of round $t + 1$ is the least arm with the fewest explorations
$E_t(i)$ if $E_t(i) < m(t + 1)$ for some arm $i$, and otherwise the least arm $i$ at which
$\frac{1}{s}\sum_{j < s} r_j(i, h)$ is largest, with $s = m(t + 1)$ and $r_j(i, h)$ the reward of
the $(j + 1)$-th round of $h$ that plays $i$, or $0$ if there is none; this mean is $0$ for $s = 0$.

Source: introduced here. -/
noncomputable def scheduleArm [NeZero k] (m : ℕ → ℕ) {t : ℕ} (h : History k t) : Fin k :=
  if ∃ a : Fin k, exploreCounts m t a < m (t + 1) then
    leastMax (fun b ↦ -(exploreCounts m t b : ℝ))
  else leastMax (fun a ↦ histMean h (m (t + 1)) a)

/-- **The arm chosen by a fixed exploration schedule is a measurable function of the history.** Let
$k \ge 1$ arms be numbered $1, \dots, k$ and let $m : \mathbb{N} \to \mathbb{N}$ be a schedule. The
exploration counts $E_t(i)$ after $t$ rounds are $E_0(i) = 0$ and, in round $t + 1$, if $E_t(i) <
m(t + 1)$ for some arm $i$, the count of the least arm with the fewest explorations goes up by $1$;
otherwise the counts do not change. After a history $h$ of $t$ rounds, the arm of round $t + 1$ is
the least arm with the fewest explorations $E_t(i)$ if $E_t(i) < m(t + 1)$ for some arm $i$, and
otherwise the least arm $i$ at which $\frac{1}{s}\sum_{j < s} r_j(i, h)$ is largest, with $s = m(t +
1)$ and $r_j(i, h)$ the reward of the $(j + 1)$-th round of $h$ that plays $i$, or $0$ if there is
none; this mean is $0$ for $s = 0$. For every $t$ this arm, as a function of the history of $t$
rounds, is measurable.

Source: derived here. -/
theorem measurable_scheduleArm [NeZero k] (m : ℕ → ℕ) (t : ℕ) :
    Measurable (scheduleArm m : History k t → Fin k) := by
  unfold scheduleArm
  split_ifs
  · exact measurable_const
  · exact measurable_leastMax.comp (measurable_pi_iff.2 fun a ↦ measurable_histMean _ a)

/-- **Bandit policy that explores on a fixed schedule.** Let $k \ge 1$ arms be numbered $1, \dots,
k$ and let $m : \mathbb{N} \to \mathbb{N}$ be a schedule. The exploration counts $E_t(i)$ after $t$
rounds are $E_0(i) = 0$ and, in round $t + 1$, if $E_t(i) < m(t + 1)$ for some arm $i$, the count of
the least arm with the fewest explorations goes up by $1$; otherwise the counts do not change. After
a history $h$ of $t$ rounds, the arm of round $t + 1$ is the least arm with the fewest explorations
$E_t(i)$ if $E_t(i) < m(t + 1)$ for some arm $i$, and otherwise the least arm $i$ at which
$\frac{1}{s}\sum_{j < s} r_j(i, h)$ is largest, with $s = m(t + 1)$ and $r_j(i, h)$ the reward of
the $(j + 1)$-th round of $h$ that plays $i$, or $0$ if there is none; this mean is $0$ for $s = 0$.
The policy plays this arm in round $t + 1$ with probability $1$.

Source: the policy that explores on a deterministic schedule fixed in advance and otherwise exploits
is from S. Vakili, K. Liu and Q. Zhao, *Deterministic Sequencing of Exploration and Exploitation for
Multi-Armed Bandit Problems*, IEEE Journal of Selected Topics in Signal Processing 7, 2013 (not
read; unverified). Introduced here: this form, with the means of the first $m(t + 1)$ rewards of
every arm. -/
noncomputable def schedule [NeZero k] (m : ℕ → ℕ) : Policy k where
  kernel t := Kernel.deterministic (scheduleArm m) (measurable_scheduleArm m t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_scheduleArm m t)

/-! ### The run on reward stacks -/

-- An arm is explored at most `m t` times in the first `t` rounds.
private theorem exploreCounts_le [NeZero k] {m : ℕ → ℕ} (hm : Monotone m) :
    ∀ t (a : Fin k), exploreCounts m t a ≤ m t := by
  intro t
  induction t with
  | zero => intro a; simp [exploreCounts]
  | succ t ih =>
    intro a
    have hmt := hm (Nat.le_succ t)
    by_cases hex : ∃ b : Fin k, exploreCounts m t b < m (t + 1)
    · simp only [exploreCounts, hex, ↓reduceIte]
      by_cases hab : a = leastMax (fun b ↦ -(exploreCounts m t b : ℝ))
      · -- The explored arm had fewer than `m (t + 1)` exploration rounds.
        obtain ⟨b, hb⟩ := hex
        have h1 := le_leastMax (fun b ↦ -(exploreCounts m t b : ℝ)) b
        rw [← hab] at h1
        have : exploreCounts m t a ≤ exploreCounts m t b := by
          have : (exploreCounts m t a : ℝ) ≤ exploreCounts m t b := by linarith
          exact_mod_cast this
        simp only [hab, ↓reduceIte]
        rw [← hab]
        omega
      · simp only [hab, ↓reduceIte, add_zero]
        exact (ih a).trans hmt
    · simp only [exploreCounts, hex, ↓reduceIte]
      exact (ih a).trans hmt

-- On the stacks `x`, the number of pulls of an arm is its number of exploration rounds plus the
-- number of exploitation rounds in which it is played.
private theorem pullCount_detRun_scheduleArm [NeZero k] (m : ℕ → ℕ) (x : ℕ → Fin k → ℝ)
    (i : Fin k) : ∀ n, pullCount i (detRun (fun _ h ↦ scheduleArm m h) x n) =
      exploreCounts m n i + ((range n).filter fun t ↦
        ¬ (∃ a : Fin k, exploreCounts m t a < m (t + 1)) ∧
        scheduleArm m (detRun (fun _ h ↦ scheduleArm m h) x t) = i).card := by
  intro n
  induction n with
  | zero => simp [exploreCounts, pullCount]
  | succ n ih =>
    rw [detRun_succ, pullCount_snoc, ih, range_add_one, filter_insert]
    simp only [exploreCounts]
    by_cases hex : ∃ a : Fin k, exploreCounts m n a < m (n + 1)
    · have harm : scheduleArm m (detRun (fun _ h ↦ scheduleArm m h) x n) =
          leastMax (fun b ↦ -(exploreCounts m n b : ℝ)) := by
        simp [scheduleArm, hex]
      simp only [hex, ↓reduceIte, not_true_eq_false, false_and, harm]
      by_cases hi : leastMax (fun b ↦ -(exploreCounts m n b : ℝ)) = i
      · simp [hi]; ring
      · simp [hi, Ne.symm hi]
    · simp only [hex, ↓reduceIte, not_false_eq_true, true_and]
      by_cases hi : scheduleArm m (detRun (fun _ h ↦ scheduleArm m h) x n) = i
      · simp only [hi, ↓reduceIte]
        rw [card_insert_of_notMem (by simp)]
        ring
      · simp [hi]

-- On the stacks `x`, the pull count of an arm `i` after `n` rounds is at most `m n`, plus one for
-- each round `t + 1 ≤ n` in which the mean of the first `m (t + 1)` entries of the stack of an
-- arm `a` is at most that of `i`.
private theorem pullCount_detRun_le [NeZero k] {m : ℕ → ℕ} (hm : Monotone m)
    (x : ℕ → Fin k → ℝ) (i a : Fin k) (n : ℕ) :
    (pullCount i (detRun (fun _ h ↦ scheduleArm m h) x n) : ℝ) ≤ m n + ∑ t ∈ range n,
      {y : ℕ → Fin k → ℝ | empMean (fun s ↦ y s a) (m (t + 1)) ≤
        empMean (fun s ↦ y s i) (m (t + 1))}.indicator 1 x := by
  set H := detRun (fun _ h ↦ scheduleArm m h) x with hH
  rw [pullCount_detRun_scheduleArm, Nat.cast_add]
  refine add_le_add (by exact_mod_cast exploreCounts_le hm n i) ?_
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun t _ ↦ ?_
  split_ifs with hP
  · obtain ⟨hex, harm⟩ := hP
    push Not at hex
    -- Every arm has at least `m (t + 1)` rewards, the first entries of its stack.
    have hcount : ∀ j, m (t + 1) ≤ pullCount j (H t) := fun j ↦ by
      rw [hH, pullCount_detRun_scheduleArm]; have := hex j; omega
    have hmean : ∀ j, histMean (H t) (m (t + 1)) j = empMean (fun s ↦ x s j) (m (t + 1)) :=
      fun j ↦ histMean_detRun _ x (hcount j)
    have harm' : leastMax (fun j ↦ histMean (H t) (m (t + 1)) j) = i := by
      have : ¬ ∃ b : Fin k, exploreCounts m t b < m (t + 1) := by push Not; exact hex
      rw [← harm]
      change _ = scheduleArm m (H t)
      simp only [scheduleArm, this, ↓reduceIte]
    have hle := le_leastMax (fun j ↦ histMean (H t) (m (t + 1)) j) a
    rw [harm', hmean, hmean] at hle
    rw [Set.indicator_of_mem (show x ∈ {y : ℕ → Fin k → ℝ | empMean (fun s ↦ y s a) (m (t + 1)) ≤
      empMean (fun s ↦ y s i) (m (t + 1))} from hle)]
    simp
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

/-! ### Regret bounds -/

/-- **With 1-subgaussian rewards, gaps Δ_i and a nondecreasing schedule m, the regret after n rounds
of exploring on the schedule is at most ∑_i Δ_i (m(n) + ∑_{t≤n} e^{−m(t)Δ_i²/4}).** Let $\nu = (P_1,
\dots, P_k)$ be a stochastic bandit with $k \ge 1$ arms whose rewards are $1$-subgaussian: for every
arm $i$, with mean $\mu_i$, a reward $X \sim P_i$ has $\mathbb{E}\, e^{\lambda(X - \mu_i)} \le
e^{\lambda^2/2}$ for every real $\lambda$. Let $\mu^* = \max_i \mu_i$ and $\Delta_i = \mu^* -
\mu_i$. For a schedule $m : \mathbb{N} \to \mathbb{N}$, the policy plays as follows in round $t = 1,
2, \dots$: if some arm has been explored fewer than $m(t)$ times, it explores the least arm with the
fewest explorations; otherwise it plays the least arm at which the mean of its first $m(t)$ rewards
is largest, the arms being numbered $1, \dots, k$. Let $R_n = n\mu^* - \mathbb{E}[X_1 + \dots +
X_n]$ be its regret after $n$ rounds, where $X_t$ is the reward of round $t$ and the expectation is
over the rewards drawn as the policy plays. If $m$ is nondecreasing, then for every $n$: $$R_n \le
\sum_i \Delta_i \Bigl(m(n) + \sum_{t=1}^n e^{-m(t)\Delta_i^2/4}\Bigr).$$

Source: derived here. The policy that explores on a deterministic schedule fixed in advance is from
S. Vakili, K. Liu and Q. Zhao, *Deterministic Sequencing of Exploration and Exploitation for
Multi-Armed Bandit Problems*, IEEE Journal of Selected Topics in Signal Processing 7, 2013 (not
read; unverified). -/
theorem regret_schedule_le [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) {m : ℕ → ℕ}
    (hm : Monotone m) (n : ℕ) :
    regret ν (schedule m) n ≤ ∑ i, (ν.maxMean - ν.mean i) * (m n + ∑ t ∈ range n,
      exp (-(m (t + 1) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4)) := by
  obtain ⟨a, ha⟩ := ν.exists_mean_eq_maxMean
  set f : ∀ t, History k t → Fin k := fun _ h ↦ scheduleArm m h
  have hf : ∀ t, Measurable (f t) := fun t ↦ measurable_scheduleArm m t
  rw [regret_eq_sum_sub_mul_integral_pullCount ν (schedule m)
    (UCB.hasFiniteMeans_of_hasSubgaussianMGF hν) n]
  refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (ν.mean_le_maxMean i))
  set P := Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law
  set E : ℕ → Set (ℕ → Fin k → ℝ) := fun t ↦ {y | empMean (fun s ↦ y s a) (m (t + 1)) ≤
    empMean (fun s ↦ y s i) (m (t + 1))}
  have hE : ∀ t, MeasurableSet (E t) := fun t ↦
    measurableSet_le (measurable_empMean_entry a _) (measurable_empMean_entry i _)
  rw [integral_canonicalLaw_eq_integral_detRun ν (schedule m) hf (fun t ↦ rfl) n
    (g := fun h ↦ (pullCount i h : ℝ)) ((measurable_of_countable Nat.cast).comp
      (measurable_pullCount i))]
  have hmeasT : Measurable fun x : ℕ → Fin k → ℝ ↦ (pullCount i (detRun f x n) : ℝ) :=
    (measurable_of_countable Nat.cast).comp ((measurable_pullCount i).comp
      (measurable_detRun hf n))
  have hTint : Integrable (fun x : ℕ → Fin k → ℝ ↦ (pullCount i (detRun f x n) : ℝ)) P :=
    (integrable_const (n : ℝ)).mono' hmeasT.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast pullCount_le i _)
  have hI : ∀ t, Integrable ((E t).indicator (1 : (ℕ → Fin k → ℝ) → ℝ)) P := fun t ↦
    (integrable_const (1 : ℝ)).indicator (hE t)
  calc ∫ x, (pullCount i (detRun f x n) : ℝ) ∂P
      ≤ ∫ x, ((m n : ℝ) + ∑ t ∈ range n, (E t).indicator 1 x) ∂P :=
        integral_mono hTint ((integrable_const _).add (integrable_finsetSum _ fun t _ ↦ hI t))
          fun x ↦ pullCount_detRun_le hm x i a n
    _ = m n + ∑ t ∈ range n, P.real (E t) := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun t _ ↦ hI t),
          integral_const, probReal_univ, one_smul, integral_finsetSum _ fun t _ ↦ hI t]
        congr 1
        exact sum_congr rfl fun t _ ↦ integral_indicator_one (hE t)
    _ ≤ m n + ∑ t ∈ range n, exp (-(m (t + 1) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) := by
        refine add_le_add_right (sum_le_sum fun t _ ↦ ?_) (m n : ℝ)
        have := ETC.measureReal_empMean_le_empMean_le_exp hν
          (sub_nonneg.2 (ha ▸ ν.mean_le_maxMean i)) (m (t + 1))
        rwa [ha] at this

-- `∑_{t < n} 1/(t + 1)² ≤ 2`.
private theorem sum_inv_sq_le (n : ℕ) : ∑ t ∈ range n, 1 / ((t : ℝ) + 1) ^ 2 ≤ 2 := by
  have key : ∀ n : ℕ, ∑ t ∈ range (n + 1), 1 / ((t : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : (0 : ℝ) < n + 1 := by positivity
      have h2 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast at ih h2 ⊢
      linarith
  rcases n with _ | n
  · simp
  · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    exact (key n).trans (by linarith)

/-- **With 1-subgaussian rewards and gaps Δ_i, the schedule ⌈(8/δ²) log t⌉ gives a regret after n
rounds at most ∑_i Δ_i ((8/δ²) log n + 3) when δ > 0 is at most every positive gap, and the schedule
⌈(log t)²⌉ a regret at most ∑_i Δ_i ((log n)² + 1 + 2e^{4/Δ_i²}) without a lower bound of the
gaps.** Let $\nu = (P_1, \dots, P_k)$ be a stochastic bandit with $k \ge 1$ arms whose rewards are
$1$-subgaussian: for every arm $i$, with mean $\mu_i$, a reward $X \sim P_i$ has $\mathbb{E}\,
e^{\lambda(X - \mu_i)} \le e^{\lambda^2/2}$ for every real $\lambda$. Let $\mu^* = \max_i \mu_i$ and
$\Delta_i = \mu^* - \mu_i$. For a schedule $m : \mathbb{N} \to \mathbb{N}$, the policy plays as
follows in round $t = 1, 2, \dots$: if some arm has been explored fewer than $m(t)$ times, it
explores the least arm with the fewest explorations; otherwise it plays the least arm at which the
mean of its first $m(t)$ rewards is largest, the arms being numbered $1, \dots, k$. Let $R_n =
n\mu^* - \mathbb{E}[X_1 + \dots + X_n]$ be its regret after $n$ rounds, where $X_t$ is the reward of
round $t$ and the expectation is over the rewards drawn as the policy plays. Here $\log$ is the
natural logarithm, with $\log 0 = 0$, and $\lceil y \rceil$ is the least natural number at least
$y$. Let $n$ be a number of rounds.

1. Let $\delta > 0$ with $\delta \le \Delta_i$ for every arm with $\Delta_i > 0$. With the schedule
   $m(t) = \lceil (8/\delta^2) \log t \rceil$: $R_n \le \sum_i \Delta_i ((8/\delta^2) \log n + 3)$.
2. With the schedule $m(t) = \lceil (\log t)^2 \rceil$:
   $R_n \le \sum_i \Delta_i ((\log n)^2 + 1 + 2 e^{4/\Delta_i^2})$, where an arm with $\Delta_i = 0$
   contributes $0$ whatever value is given to its term $e^{4/\Delta_i^2}$.

Source: a regret of the order of $\log n$ for exploration on a deterministic schedule when a lower
bound of the gaps is known, and slightly above the order of $\log n$ without it, for light-tailed
rewards, are results of S. Vakili, K. Liu and Q. Zhao, *Deterministic Sequencing of Exploration and
Exploitation for Multi-Armed Bandit Problems*, IEEE Journal of Selected Topics in Signal Processing
7, 2013 (not read; unverified). Derived here: the constants of these two schedules for
$1$-subgaussian rewards, and the proofs. -/
theorem regret_schedule_log_le [NeZero k] {ν : StochasticBandit k}
    (hν : ∀ i, HasSubgaussianMGF (fun x ↦ x - ν.mean i) 1 (ν.law i)) (n : ℕ) :
    (∀ δ : ℝ, 0 < δ → (∀ i, ν.mean i < ν.maxMean → δ ≤ ν.maxMean - ν.mean i) →
      regret ν (schedule fun t ↦ ⌈8 / δ ^ 2 * log t⌉₊) n ≤
        ∑ i, (ν.maxMean - ν.mean i) * (8 / δ ^ 2 * log n + 3)) ∧
    regret ν (schedule fun t ↦ ⌈log t ^ 2⌉₊) n ≤
      ∑ i, (ν.maxMean - ν.mean i) *
        (log n ^ 2 + 1 + 2 * exp (4 / (ν.maxMean - ν.mean i) ^ 2)) := by
  have hlog0 : ∀ t : ℕ, 0 ≤ log (t : ℝ) := fun t ↦ log_natCast_nonneg t
  have hlogmono : Monotone fun t : ℕ ↦ log (t : ℝ) := by
    intro s t hst
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simpa using hlog0 t
    · exact log_le_log (by exact_mod_cast hs) (by exact_mod_cast hst)
  -- `exp (-2 log (t + 1)) = 1 / (t + 1)²`.
  have hexp2 : ∀ t : ℕ, exp (-(2 * log ((t + 1 : ℕ) : ℝ))) = 1 / ((t : ℝ) + 1) ^ 2 := by
    intro t
    rw [exp_neg, ← log_rpow (by positivity), exp_log (by positivity)]
    push_cast
    rw [one_div, Real.rpow_two]
  -- The arms with gap `0` contribute nothing; the others are handled by the general bound.
  have reduce : ∀ (m : ℕ → ℕ), Monotone m → ∀ B : Fin k → ℝ,
      (∀ i, ν.mean i < ν.maxMean → (m n : ℝ) + ∑ t ∈ range n,
        exp (-(m (t + 1) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 / 4) ≤ B i) →
      regret ν (schedule m) n ≤ ∑ i, (ν.maxMean - ν.mean i) * B i := by
    intro m hm B hB
    refine (regret_schedule_le hν hm n).trans (sum_le_sum fun i _ ↦ ?_)
    rcases (ν.mean_le_maxMean i).lt_or_eq with hlt | heq
    · exact mul_le_mul_of_nonneg_left (hB i hlt) (by linarith)
    · rw [heq, sub_self, zero_mul, zero_mul]
  refine ⟨fun δ hδ hgap ↦ ?_, ?_⟩
  · have hm : Monotone fun t : ℕ ↦ ⌈8 / δ ^ 2 * log t⌉₊ := fun s t hst ↦
      Nat.ceil_mono (mul_le_mul_of_nonneg_left (hlogmono hst) (by positivity))
    refine reduce _ hm _ fun i hi ↦ ?_
    have hΔ := hgap i hi
    have hceil : (⌈8 / δ ^ 2 * log n⌉₊ : ℝ) ≤ 8 / δ ^ 2 * log n + 1 :=
      (Nat.ceil_lt_add_one (by have := hlog0 n; positivity)).le
    have hsum : ∑ t ∈ range n, exp (-(⌈8 / δ ^ 2 * log ((t + 1 : ℕ) : ℝ)⌉₊ : ℝ) *
        (ν.maxMean - ν.mean i) ^ 2 / 4) ≤ 2 := by
      refine le_trans (sum_le_sum fun t _ ↦ ?_) (sum_inv_sq_le n)
      rw [← hexp2]
      refine exp_le_exp.2 ?_
      have hL := hlog0 (t + 1)
      have hc := Nat.le_ceil (8 / δ ^ 2 * log ((t + 1 : ℕ) : ℝ))
      have hsq : δ ^ 2 ≤ (ν.maxMean - ν.mean i) ^ 2 := pow_le_pow_left₀ hδ.le hΔ 2
      have h1 : 8 / δ ^ 2 * log ((t + 1 : ℕ) : ℝ) * (ν.maxMean - ν.mean i) ^ 2 ≥
          8 * log ((t + 1 : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, mul_comm (8 * _ / _), ← mul_div_assoc,
          ge_iff_le, le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    linarith
  · have hm : Monotone fun t : ℕ ↦ ⌈log t ^ 2⌉₊ := fun s t hst ↦
      Nat.ceil_mono (pow_le_pow_left₀ (hlog0 s) (hlogmono hst) 2)
    refine reduce _ hm _ fun i hi ↦ ?_
    set Δ := ν.maxMean - ν.mean i
    have hΔ : 0 < Δ := by simp only [Δ]; linarith
    set c := Δ ^ 2 / 4
    have hc : 0 < c := by positivity
    have hceil : (⌈log n ^ 2⌉₊ : ℝ) ≤ log n ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hsum : ∑ t ∈ range n, exp (-(⌈log ((t + 1 : ℕ) : ℝ) ^ 2⌉₊ : ℝ) * Δ ^ 2 / 4) ≤
        2 * exp (4 / Δ ^ 2) := by
      have : ∑ t ∈ range n, exp (-(⌈log ((t + 1 : ℕ) : ℝ) ^ 2⌉₊ : ℝ) * Δ ^ 2 / 4) ≤
          ∑ t ∈ range n, exp (4 / Δ ^ 2) * (1 / ((t : ℝ) + 1) ^ 2) := by
        refine sum_le_sum fun t _ ↦ ?_
        rw [← hexp2, ← exp_add]
        refine exp_le_exp.2 ?_
        set L := log ((t + 1 : ℕ) : ℝ)
        have hcl := Nat.le_ceil (L ^ 2)
        -- `-c L² ≤ 1/c - 2 L`, with `1/c = 4/Δ²`.
        have h1 : -(c * L ^ 2) ≤ 4 / Δ ^ 2 + -(2 * L) := by
          have e : 4 / Δ ^ 2 = 1 / c := by simp only [c]; field_simp
          rw [e]
          have : 0 ≤ (c * L - 1) ^ 2 / c := by positivity
          have e2 : (c * L - 1) ^ 2 / c = c * L ^ 2 - 2 * L + 1 / c := by field_simp; ring
          linarith
        have h2 : -((⌈L ^ 2⌉₊ : ℝ)) * Δ ^ 2 / 4 ≤ -(c * L ^ 2) := by
          simp only [c]
          have := mul_le_mul_of_nonneg_right hcl (by positivity : (0 : ℝ) ≤ Δ ^ 2 / 4)
          nlinarith
        linarith
      refine this.trans ?_
      rw [← mul_sum, mul_comm]
      exact mul_le_mul_of_nonneg_right (sum_inv_sq_le n) (exp_pos _).le
    linarith

end Cslib.MachineLearning.Bandit.ExplorationSchedule
