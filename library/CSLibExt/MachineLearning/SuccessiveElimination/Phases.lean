/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith

/-!
# Successive elimination: surviving arms and sample counts

The phases of successive elimination with unknown biases (Even-Dar, Mannor and Mansour,
Algorithm 3, p. 1086) for `k` arms, with arbitrary real estimates `q t i` and radii `r t`. Read
`q t i` as the empirical mean of arm `i` after `t` samples of it and `r t` as the confidence radius
after `t` samples; the values at `t = 0` are not used. Phase `t` samples every surviving arm once
more, so that each survivor then has `t + 1` samples, and removes every surviving arm whose
estimate is at least `2 * r (t + 1)` below the estimate of another survivor.

## Main definitions

* `active q r t`: the arms that survive the first `t` phases (every arm when `t = 0`). It is
  defined for every `t`, also once a single arm remains.
* `samplesThrough q r T`: the number of samples drawn in the phases `t < T`, where a phase counts
  only when at least two arms survive at its start.
* `armSamplesThrough q r T i`: the number of those samples drawn from arm `i`.

## Main statements

Assume `|q t i - μ i| < r t` for every `t ≥ 1` and every arm `i`, and let `best` be an arm of
largest mean `μ best`.

* `mem_active_of_forall_le`: `best` survives every phase.
* `notMem_active_of_four_mul_le`: an arm `i` with `4 * r t ≤ μ best - μ i` for some `t ≥ 1` does
  not survive the first `t` phases.
* `active_eq_singleton`: for cutoffs `c i ≥ 1` with `4 * r (c i) ≤ μ best - μ i` for every arm
  `i ≠ best`, only `best` survives from the largest cutoff on.
* `armSamplesThrough_le_cutoff`, `samplesThrough_le_sum_add_sup` and
  `samplesThrough_le_two_mul_sum`: the sample counts these cutoffs bound.

## References

* E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for the
  Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
  1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>: Section 2.1
  (p. 1082), Section 3.1 (pp. 1085–1087), Algorithm 3 (p. 1086), Theorem 8 (pp. 1086–1087) and
  its proof (p. 1087).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.SuccessiveElimination

variable {k : ℕ}

/-- **Arms surviving the phases of successive elimination.** Let $k \in \mathbb{N}$, and for each
$t \in \mathbb{N}$ and each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i) \in \mathbb{R}$ and
$r_t \in \mathbb{R}$. The surviving sets $S_t$ are given by $S_0 = \{0, \dots, k - 1\}$ and, for
every $t \in \mathbb{N}$,

$$S_{t+1} = \{ i \in S_t : q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1} \text{ for all } j \in S_t \}.$$

The values $q_0$ and $r_0$ are not used, and the sets are defined for every $t$, also once at most
one arm remains. In successive elimination, $q_t(i)$ is the empirical mean of arm $i$ after $t$
samples and $r_t$ a confidence radius: phase $t$ samples every arm of $S_t$ once more and keeps the
arms of $S_{t+1}$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1
(pp. 1085–1087), Algorithm 3 (p. 1086). The source states the rule for $n$ arms, the empirical
means $\hat p^t_a$ and the radii $\alpha_t = \sqrt{\ln(c n t^2 / \delta) / t}$, for a constant $c$
and a confidence parameter $\delta > 0$: after each arm of the surviving set $S$ is sampled once
more, every arm $a \in S$ with $\hat p^t_{\max} - \hat p^t_a \ge 2 \alpha_t$ is removed, where
$\hat p^t_{\max}$ is the largest $\hat p^t_a$ over $a \in S$, and the algorithm stops once one arm
remains. The source does not consider other estimates or radii; here the sets are defined for
arbitrary real $q_t(i)$ and $r_t$ and for every $t$, also after the source's algorithm stops. -/
noncomputable def active (q : ℕ → Fin k → ℝ) (r : ℕ → ℝ) : ℕ → Finset (Fin k)
  | 0 => univ
  | t + 1 => (active q r t).filter fun i =>
      ∀ j ∈ active q r t, q (t + 1) j - q (t + 1) i < 2 * r (t + 1)

variable {q : ℕ → Fin k → ℝ} {r : ℕ → ℝ}

/-- **Every arm survives zero phases.** For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$), the set $S_0$ of arms
surviving zero phases of successive elimination is the set $\{0, \dots, k - 1\}$ of all arms.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3
(p. 1086), which starts from the set $S = A$ of all arms. -/
@[simp] theorem active_zero : active q r 0 = univ := rfl

/-- **One phase of successive elimination.** For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$), and every
$t \in \mathbb{N}$, the set $S_{t+1}$ of arms surviving $t + 1$ phases is the set of arms
$i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3
(p. 1086), for its empirical means and radii $\alpha_t$; here for arbitrary real $q_t(i)$ and
$r_t$. -/
theorem active_succ (t : ℕ) :
    active q r (t + 1) = (active q r t).filter fun i =>
      ∀ j ∈ active q r t, q (t + 1) j - q (t + 1) i < 2 * r (t + 1) := rfl

/-- **Membership after one more phase.** For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$), every $t \in \mathbb{N}$
and every arm $i$: $i \in S_{t+1}$ if and only if $i \in S_t$ and
$q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$, where $S_t$ is the set of arms
surviving $t$ phases of successive elimination.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, Algorithm 3, p. 1086. The condition is the retention rule, here stated for arbitrary
real estimates and radii.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem mem_active_succ {t : ℕ} {i : Fin k} :
    i ∈ active q r (t + 1) ↔
      i ∈ active q r t ∧ ∀ j ∈ active q r t, q (t + 1) j - q (t + 1) i < 2 * r (t + 1) := by
  rw [active_succ, mem_filter]

private theorem active_succ_subset (t : ℕ) : active q r (t + 1) ⊆ active q r t :=
  filter_subset _ _

/-- **Surviving sets shrink.** For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$), the sets $S_t$ of arms
surviving $t$ phases of successive elimination satisfy $S_u \subseteq S_t$ whenever
$t \le u$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, Algorithm 3, p. 1086. The source removes arms from the active set. The inclusion here
compares the surviving sets at any two ordered phases.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem active_antitone : Antitone (active q r) :=
  antitone_nat_of_succ_le active_succ_subset

/-- **Some arm always survives when the radii are positive.** Let $k \ge 1$, let
$q_t(i) \in \mathbb{R}$ for $t \in \mathbb{N}$ and $i \in \{0, \dots, k - 1\}$, and let
$r_t \in \mathbb{R}$ with $r_t > 0$ for every $t \ge 1$. Then for every $t \in \mathbb{N}$ the
set $S_t$ of arms surviving $t$ phases of successive elimination is nonempty.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, Algorithm 3, p. 1086. The source uses positive confidence radii. This statement allows
any strictly positive radii and arbitrary real estimates.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem active_nonempty [NeZero k] (hr : ∀ t, 0 < t → 0 < r t) :
    ∀ t, (active q r t).Nonempty
  | 0 => univ_nonempty
  | t + 1 => by
    obtain ⟨i, hi, hmax⟩ :=
      (active q r t).exists_max_image (q (t + 1)) (active_nonempty hr t)
    refine ⟨i, mem_active_succ.2 ⟨hi, fun j hj => ?_⟩⟩
    have h1 := hmax j hj
    have h2 := hr (t + 1) t.succ_pos
    linarith

/-- **Successive elimination keeps an arm of largest mean.** For each $t \in \mathbb{N}$ and each
arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving
sets of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of
$i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let
$\mu_i \in \mathbb{R}$ for each arm $i$, and let $b$ be an arm with $\mu_j \le \mu_b$ for every
arm $j$. If $|q_t(i) - \mu_i| < r_t$ for every $t \ge 1$ and every arm $i$, then $b \in S_t$ for
every $t \in \mathbb{N}$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof
of Theorem 8 (p. 1087). The source states it for Algorithm 3 (p. 1086), for a unique arm $a_1$
of largest mean, with $\Delta_i = p_1 - p_i > 0$ for $i = 2, \dots, n$ (Theorem 8,
pp. 1086–1087), on the event that $|\hat p^t_a - p_a| \le \alpha_t$ for every time $t$ and every
surviving arm $a$. Here the bands are strict, $|q_t(i) - \mu_i| < r_t$, and hold for every arm;
any arm of largest mean may be taken, ties allowed. -/
theorem mem_active_of_forall_le {μ : Fin k → ℝ} {best : Fin k} (hbest : ∀ j, μ j ≤ μ best)
    (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t) : ∀ t, best ∈ active q r t
  | 0 => mem_univ _
  | t + 1 => by
    refine mem_active_succ.2 ⟨mem_active_of_forall_le hbest hband t, fun j _ => ?_⟩
    have h1 := abs_lt.1 (hband (t + 1) t.succ_pos j)
    have h2 := abs_lt.1 (hband (t + 1) t.succ_pos best)
    have h3 := hbest j
    linarith [h1.2, h2.1]

/-- **Successive elimination removes an arm whose gap is at least four radii.** For each
$t \in \mathbb{N}$ and each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and
let $S_t$ be the surviving sets of successive elimination: $S_0$ is the set of all arms and
$S_{t+1}$ is the set of $i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every
$j \in S_t$. Let $\mu_i \in \mathbb{R}$ for each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$
for every arm $j$, and assume $|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. Then
every arm $i$ and every $t \ge 1$ with $4 r_t \le \mu_b - \mu_i$ satisfy $i \notin S_t$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof
of Theorem 8 (p. 1087). The source states it for Algorithm 3 (p. 1086), for a unique arm $a_1$ of
largest mean, with $\Delta_i = p_1 - p_i > 0$ for $i = 2, \dots, n$, on the event that every
estimate is within $\alpha_t$ of its mean: a non-best arm $a_i$ is eliminated once a time $t_i$
with $\Delta_i - 2 \alpha_{t_i} \ge 2 \alpha_{t_i}$, that is $4 \alpha_{t_i} \le \Delta_i$, is
reached. Here the bands are strict and hold for every arm, and $b$ is any arm of largest mean. -/
theorem notMem_active_of_four_mul_le {μ : Fin k → ℝ} {best : Fin k}
    (hbest : ∀ j, μ j ≤ μ best) (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t)
    {i : Fin k} {t : ℕ} (ht : 0 < t) (hgap : 4 * r t ≤ μ best - μ i) :
    i ∉ active q r t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  intro hi
  have h0 := (mem_active_succ.1 hi).2 best (mem_active_of_forall_le hbest hband s)
  have h1 := abs_lt.1 (hband (s + 1) s.succ_pos i)
  have h2 := abs_lt.1 (hband (s + 1) s.succ_pos best)
  linarith [h1.2, h2.1]

/-- **Samples drawn by successive elimination in its first phases.** For each $t \in \mathbb{N}$
and each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the
surviving sets of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of
$i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. For
$T \in \mathbb{N}$, the number of samples drawn in the first $T$ phases is

$$\sum_{t < T,\ |S_t| \ge 2} |S_t|,$$

as phase $t$ samples each arm of $S_t$ once, and a phase that starts with at most one surviving
arm draws no sample.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3
(p. 1086), in which each phase samples every surviving arm once and which stops once one arm
remains. -/
noncomputable def samplesThrough (q : ℕ → Fin k → ℝ) (r : ℕ → ℝ) (T : ℕ) : ℕ :=
  ∑ t ∈ (range T).filter (fun t => 1 < #(active q r t)), #(active q r t)

/-- **Samples of one arm drawn by successive elimination in its first phases.** For each
$t \in \mathbb{N}$ and each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and
let $S_t$ be the surviving sets of successive elimination: $S_0$ is the set of all arms and
$S_{t+1}$ is the set of $i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every
$j \in S_t$. For $T \in \mathbb{N}$ and an arm $i$, the number of samples of $i$ drawn in the first
$T$ phases is the number of $t < T$ with $|S_t| \ge 2$ and $i \in S_t$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3
(p. 1086), in which each phase samples every surviving arm once and which stops once one arm
remains. -/
noncomputable def armSamplesThrough (q : ℕ → Fin k → ℝ) (r : ℕ → ℝ) (T : ℕ) (i : Fin k) : ℕ :=
  #((range T).filter fun t => 1 < #(active q r t) ∧ i ∈ active q r t)

/-- **The sample count is the sum of the per-arm counts.** For estimates
$q_t(i) \in \mathbb{R}$ and radii $r_t \in \mathbb{R}$ ($t \in \mathbb{N}$,
$i \in \{0, \dots, k - 1\}$) and every $T \in \mathbb{N}$, the number
$\sum_{t < T,\ |S_t| \ge 2} |S_t|$ of samples that successive elimination draws in its first $T$
phases equals $\sum_i N_T(i)$, where $N_T(i)$ is the number of $t < T$ with $|S_t| \ge 2$ and
$i \in S_t$, and $S_t$ is the set of arms surviving $t$ phases.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, Algorithm 3, p. 1086. The source samples each surviving arm once per nonterminal phase;
the identity here counts those samples by arm at a given phase horizon.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem samplesThrough_eq_sum_armSamplesThrough (T : ℕ) :
    samplesThrough q r T = ∑ i, armSamplesThrough q r T i := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (range T).filter fun t => 1 < #(active q r t)) (t := (univ : Finset (Fin k)))
    (fun t i => i ∈ active q r t)
  have h1 : ∀ t, (univ : Finset (Fin k)).bipartiteAbove (fun t i => i ∈ active q r t) t =
      active q r t := fun t => by
    ext i
    simp
  have h2 : ∀ i, ((range T).filter fun t => 1 < #(active q r t)).bipartiteBelow
      (fun t i => i ∈ active q r t) i =
        (range T).filter fun t => 1 < #(active q r t) ∧ i ∈ active q r t := fun i => by
    ext t
    simp [and_assoc]
  simp only [h1, h2] at h
  unfold samplesThrough armSamplesThrough
  exact h

/-- **The sample count after one more phase.** For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$) and every
$T \in \mathbb{N}$, the number of samples drawn in the first $T + 1$ phases is the number drawn
in the first $T$ phases plus $|S_T|$ when $|S_T| \ge 2$, and plus $0$ otherwise, where $S_T$ is
the set of arms surviving $T$ phases of successive elimination.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, Algorithm 3, p. 1086. The increment counts one sample for each surviving arm of a
nonterminal phase and excludes samples after stopping.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem samplesThrough_succ (T : ℕ) :
    samplesThrough q r (T + 1) =
      samplesThrough q r T + if 1 < #(active q r T) then #(active q r T) else 0 := by
  simp only [samplesThrough, sum_filter, sum_range_succ]

/-- **The sample count is monotone in the number of phases.** For estimates
$q_t(i) \in \mathbb{R}$ and radii $r_t \in \mathbb{R}$ ($t \in \mathbb{N}$,
$i \in \{0, \dots, k - 1\}$), the number of samples that successive elimination draws in its
first $T$ phases is monotone in $T \in \mathbb{N}$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, JMLR 7 (2006), 1079–1105,
§3.1, Algorithm 3, p. 1086. The source samples each surviving arm in each nonterminal phase;
the monotonicity statement concerns the cumulative number of such draws.
<https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf> -/
theorem samplesThrough_mono : Monotone (samplesThrough q r) :=
  monotone_nat_of_le_succ fun T => by rw [samplesThrough_succ]; omega

/-- **No samples once at most one arm survives.** For estimates $q_t(i) \in \mathbb{R}$ and radii
$r_t \in \mathbb{R}$ ($t \in \mathbb{N}$, $i \in \{0, \dots, k - 1\}$), let $c \in \mathbb{N}$ be
such that at most one arm survives $c$ phases of successive elimination, $|S_c| \le 1$. Then for
every $T \ge c$ the number of samples drawn in the first $T$ phases equals the number drawn in the
first $c$ phases.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3
(p. 1086), which stops sampling once one arm remains; here the phases continue to be defined
after that and draw no sample. -/
theorem samplesThrough_eq_of_card_le_one {c : ℕ} (hc : #(active q r c) ≤ 1) {T : ℕ}
    (hT : c ≤ T) : samplesThrough q r T = samplesThrough q r c := by
  induction T, hT using Nat.le_induction with
  | base => rfl
  | succ T hcT ih =>
    have := card_le_card (active_antitone hcT : active q r T ⊆ active q r c)
    rw [samplesThrough_succ, ih]
    split_ifs with h
    · omega
    · rfl

private theorem armSamplesThrough_le_of_card_le_one {c : ℕ} (hc : #(active q r c) ≤ 1) (T : ℕ)
    (i : Fin k) : armSamplesThrough q r T i ≤ c := by
  calc armSamplesThrough q r T i ≤ #(range c) := by
        refine card_le_card fun t ht => ?_
        rw [mem_filter] at ht
        rw [mem_range]
        by_contra h
        have := card_le_card (active_antitone (not_lt.1 h) : active q r t ⊆ active q r c)
        omega
    _ = c := card_range c

private theorem armSamplesThrough_le_of_notMem {c : ℕ} {i : Fin k} (hi : i ∉ active q r c)
    (T : ℕ) : armSamplesThrough q r T i ≤ c := by
  calc armSamplesThrough q r T i ≤ #(range c) := by
        refine card_le_card fun t ht => ?_
        rw [mem_filter] at ht
        rw [mem_range]
        by_contra h
        exact hi (active_antitone (not_lt.1 h) ht.2.2)
    _ = c := card_range c

/-- **Samples of a suboptimal arm under successive elimination.** For each $t \in \mathbb{N}$ and
each arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the
surviving sets of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of
$i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let
$\mu_i \in \mathbb{R}$ for each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$ for every arm
$j$, and assume $|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. If an arm $i$ and
a natural number $c \ge 1$ satisfy $4 r_c \le \mu_b - \mu_i$, then for every $T \in \mathbb{N}$ the
number of $t < T$ with $|S_t| \ge 2$ and $i \in S_t$, the number of samples of $i$ drawn in the
first $T$ phases, is at most $c$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof
of Theorem 8 (p. 1087). The source states it for Algorithm 3 (p. 1086), for a unique arm $a_1$ of
largest mean, with $\Delta_i = p_1 - p_i > 0$ for $i = 2, \dots, n$, on the event that every
estimate is within $\alpha_t$ of its mean: a non-best arm $a_i$ is eliminated once a time $t_i$
with $\Delta_i - 2 \alpha_{t_i} \ge 2 \alpha_{t_i}$ is reached, and its count of arm samples
takes $t_i$ samples of $a_i$. Here the bands are strict and hold for every arm, $b$ is any arm of
largest mean, and the time $c$ is any time with $4 r_c \le \mu_b - \mu_i$, the source's condition
on $t_i$. -/
theorem armSamplesThrough_le_cutoff {μ : Fin k → ℝ} {best : Fin k}
    (hbest : ∀ j, μ j ≤ μ best) (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t)
    {i : Fin k} {c : ℕ} (hc : 0 < c) (hgap : 4 * r c ≤ μ best - μ i) (T : ℕ) :
    armSamplesThrough q r T i ≤ c :=
  armSamplesThrough_le_of_notMem (notMem_active_of_four_mul_le hbest hband hc hgap) T

/-- **Successive elimination ends with the best arm.** For each $t \in \mathbb{N}$ and each arm
$i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving sets
of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of $i \in S_t$
with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let $\mu_i \in \mathbb{R}$ for
each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$ for every arm $j$, and assume
$|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. Let $c_i \in \mathbb{N}$ for each
arm $i$ (the value $c_b$ is not used) with $c_i \ge 1$ and $4 r_{c_i} \le \mu_b - \mu_i$ for every
arm $i \ne b$, and let $C$ be the largest $c_i$ over the arms $i \ne b$, with $C = 0$ when $b$ is
the only arm. Then $S_t = \{b\}$ for every $t \ge C$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof
of Theorem 8 (p. 1087). The source states for Algorithm 3 (p. 1086), for a unique arm of largest
mean, on the event that every estimate is within $\alpha_t$ of its mean, that the best arm is
never eliminated and that every non-best arm eventually is. Here the bands are strict and hold
for every arm, and the times $c_i$, with $4 r_{c_i} \le \mu_b - \mu_i$ as for the source's
elimination times $t_i$, are given. -/
theorem active_eq_singleton {μ : Fin k → ℝ} {best : Fin k}
    (hbest : ∀ j, μ j ≤ μ best) (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t)
    (c : Fin k → ℕ) (hc : ∀ i, i ≠ best → 0 < c i ∧ 4 * r (c i) ≤ μ best - μ i)
    {t : ℕ} (ht : (univ.erase best).sup c ≤ t) : active q r t = {best} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_active_of_forall_le hbest hband t, fun i hi => ?_⟩
  by_contra hne
  have hle : c i ≤ t := (le_sup (mem_erase.2 ⟨hne, mem_univ i⟩)).trans ht
  exact notMem_active_of_four_mul_le hbest hband (hc i hne).1 (hc i hne).2
    (active_antitone hle hi)

/-- **The sample count stops growing at the largest cutoff.** For each $t \in \mathbb{N}$ and each
arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving
sets of successive elimination. Let $\mu_i \in \mathbb{R}$ for each arm $i$, let $b$ be an arm
with $\mu_j \le \mu_b$ for every arm $j$, and assume $|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$
and every arm $j$. Let $c_i \in \mathbb{N}$ for each arm $i$ (the value $c_b$ is not used) with
$c_i \ge 1$ and $4 r_{c_i} \le \mu_b - \mu_i$ for every arm $i \ne b$, and let $C$ be the largest
$c_i$ over the arms $i \ne b$, with $C = 0$ when $b$ is the only arm. Then for every $T \ge C$ the
number of samples drawn in the first $T$ phases equals the number drawn in the first $C$ phases.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Algorithm 3
(p. 1086), which stops once one arm remains, and the proof of Theorem 8 (p. 1087), for a unique
arm of largest mean and the event that every estimate is within $\alpha_t$ of its mean. Here the
bands are strict and hold for every arm, and the times $c_i$ are given. -/
theorem samplesThrough_eq_sup {μ : Fin k → ℝ} {best : Fin k}
    (hbest : ∀ j, μ j ≤ μ best) (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t)
    (c : Fin k → ℕ) (hc : ∀ i, i ≠ best → 0 < c i ∧ 4 * r (c i) ≤ μ best - μ i)
    {T : ℕ} (hT : (univ.erase best).sup c ≤ T) :
    samplesThrough q r T = samplesThrough q r ((univ.erase best).sup c) :=
  samplesThrough_eq_of_card_le_one
    (by rw [active_eq_singleton hbest hband c hc le_rfl, card_singleton]) hT

/-- **Sample count of successive elimination.** For each $t \in \mathbb{N}$ and each arm
$i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving sets
of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of $i \in S_t$
with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let $\mu_i \in \mathbb{R}$ for
each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$ for every arm $j$, and assume
$|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. Let $c_i \in \mathbb{N}$ for each
arm $i$ (the value $c_b$ is not used) with $c_i \ge 1$ and $4 r_{c_i} \le \mu_b - \mu_i$ for every
arm $i \ne b$, and let $C$ be the largest $c_i$ over the arms $i \ne b$, with $C = 0$ when $b$ is
the only arm. Then for every $T \in \mathbb{N}$ the number of samples drawn in the first $T$
phases, $\sum_{t < T,\ |S_t| \ge 2} |S_t|$, is at most $\sum_{i \ne b} c_i + C$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof
of Theorem 8 (p. 1087). The source states for Algorithm 3 (p. 1086), for arms indexed so that
$p_1 > p_2 > \dots > p_n$ (Section 2.1, p. 1082), on the event that every estimate is within
$\alpha_t$ of its mean, that the number of arm samples is $2 t_2 + \sum_{i=3}^{n} t_i$, where
$t_i$ is the time by which the non-best arm $a_i$ is eliminated. Here the conclusion is the upper
bound $\sum_{i \ne b} c_i + C$, for strict bands holding for every arm, any arm $b$ of largest
mean and given times $c_i$. -/
theorem samplesThrough_le_sum_add_sup {μ : Fin k → ℝ} {best : Fin k}
    (hbest : ∀ j, μ j ≤ μ best) (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t)
    (c : Fin k → ℕ) (hc : ∀ i, i ≠ best → 0 < c i ∧ 4 * r (c i) ≤ μ best - μ i) (T : ℕ) :
    samplesThrough q r T ≤ ∑ i ∈ univ.erase best, c i + (univ.erase best).sup c := by
  rw [samplesThrough_eq_sum_armSamplesThrough, ← add_sum_erase _ _ (mem_univ best), add_comm]
  refine add_le_add (sum_le_sum fun i hi => ?_) ?_
  · have hne := ne_of_mem_erase hi
    exact armSamplesThrough_le_cutoff hbest hband (hc i hne).1 (hc i hne).2 T
  · refine armSamplesThrough_le_of_card_le_one ?_ T best
    rw [active_eq_singleton hbest hband c hc le_rfl, card_singleton]

/-- **Sample count of successive elimination, doubled form.** For each $t \in \mathbb{N}$ and each
arm $i \in \{0, \dots, k - 1\}$ let $q_t(i), r_t \in \mathbb{R}$, and let $S_t$ be the surviving
sets of successive elimination: $S_0$ is the set of all arms and $S_{t+1}$ is the set of
$i \in S_t$ with $q_{t+1}(j) - q_{t+1}(i) < 2 r_{t+1}$ for every $j \in S_t$. Let
$\mu_i \in \mathbb{R}$ for each arm $i$, let $b$ be an arm with $\mu_j \le \mu_b$ for every arm
$j$, and assume $|q_s(j) - \mu_j| < r_s$ for every $s \ge 1$ and every arm $j$. Let
$c_i \in \mathbb{N}$ for each arm $i$ (the value $c_b$ is not used) with $c_i \ge 1$ and
$4 r_{c_i} \le \mu_b - \mu_i$ for every arm $i \ne b$. Then for every $T \in \mathbb{N}$ the number
of samples drawn in the first $T$ phases, $\sum_{t < T,\ |S_t| \ge 2} |S_t|$, is at most
$2 \sum_{i \ne b} c_i$.

Source: E. Even-Dar, S. Mannor and Y. Mansour, *Action Elimination and Stopping Conditions for
the Multi-Armed Bandit and Reinforcement Learning Problems*, J. Mach. Learn. Res. 7 (2006),
1079–1105, <https://www.jmlr.org/papers/volume7/evendar06a/evendar06a.pdf>, Section 3.1, proof
of Theorem 8 (p. 1087). The source states for Algorithm 3 (p. 1086), for arms indexed so that
$p_1 > p_2 > \dots > p_n$ (Section 2.1, p. 1082), on the event that every estimate is within
$\alpha_t$ of its mean, that the number of arm samples is $2 t_2 + \sum_{i=3}^{n} t_i$, where
$t_i$ is the time by which the non-best arm $a_i$ is eliminated. The bound
$2 \sum_{i \ne b} c_i$, for strict bands holding for every arm, any arm $b$ of largest mean and
given times $c_i$, is derived here. -/
theorem samplesThrough_le_two_mul_sum {μ : Fin k → ℝ} {best : Fin k}
    (hbest : ∀ j, μ j ≤ μ best) (hband : ∀ t, 0 < t → ∀ i, |q t i - μ i| < r t)
    (c : Fin k → ℕ) (hc : ∀ i, i ≠ best → 0 < c i ∧ 4 * r (c i) ≤ μ best - μ i) (T : ℕ) :
    samplesThrough q r T ≤ 2 * ∑ i ∈ univ.erase best, c i := by
  have hsup : (univ.erase best).sup c ≤ ∑ i ∈ univ.erase best, c i :=
    Finset.sup_le fun i hi => single_le_sum (fun _ _ => Nat.zero_le _) hi
  have := samplesThrough_le_sum_add_sup hbest hband c hc T
  omega

end Cslib.MachineLearning.SuccessiveElimination
