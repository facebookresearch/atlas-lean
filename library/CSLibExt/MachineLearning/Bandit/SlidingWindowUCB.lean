/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Sliding-window optimism when the arms change

A bandit algorithm trusts its old data. When the mean rewards of the arms change from time to time,
old data mislead. What does a learner guarantee that only remembers the last $\tau$ rounds?

**Setting.** There are $n$ rounds and a set $\iota$ of arms. The world is in a state
$\omega_s \in \alpha$ in round $s$, with $\alpha$ finite; the states of the rounds are independent,
the state of round $s$ with law $q_s$, and the laws may change from round to round. The reward of
arm $i$ in round $s$ is $x_s(i) = r(\omega_s)(i) \in [0, 1]$, with mean $m_s(i)$; rewards and means
of rounds $s \ge n$ are read as $0$. A policy $A$ chooses the arm $A_t$ of round $t$ from the states
of the rounds before $t$: it may use everything that happened before the round, also rewards that a
learner would not see. Let $N_t(i)$ and $S_t(i)$ be the number of plays and the sum of the rewards
of arm $i$ in the rounds $s$ with $t - \tau \le s < t$. A sliding-window UCB policy plays an arm of
largest index $S_t(i)/N_t(i) + \sqrt{3 \log n / (2 N_t(i))}$, with index $+\infty$ when
$N_t(i) = 0$, ties broken by any rule. $\Upsilon$ is the number of rounds $1 \le u < n$ with
$m_u \ne m_{u-1}$, and $g_t(i) = \max_j m_t(j) - m_t(i)$ is the gap of arm $i$ in round $t$.

* `reward`, `mean`: the rewards $x_s(i)$ and their means $m_s(i)$; an outcome has the probability
  $\prod_s q_s(\omega_s)$.
* `windowCount`, `windowSum`, `ucbIndex`: $N_t(i)$, $S_t(i)$ and the index.
* `IsSlidingWindowUCB`: the two conditions on a policy; `slidingWindowUCB` (with `ucbChoice`,
  `ucbHistory`): one policy that satisfies them, by `isSlidingWindowUCB_slidingWindowUCB`.
* `deviation`, `maxMean`, `gap`, `changes`: $D_t(i) = \sum (x_s(i) - m_s(i))$ over the plays of $i$
  in the window, $\max_j m_t(j)$, $g_t(i)$ and $\Upsilon$.
* `deviation_prob_le`: for every policy whose arm in a round depends only on the earlier rounds and
  $n \ge 1$, $\Pr(N_t(i) \ge 1,\ |D_t(i)| \ge \sqrt{3 N_t(i) \log n / 2}) \le 2 \min(\tau, t)/n^3$.
* `badPlays_le`: for $n \ge 2$, $\tau \ge 1$ and $\Delta > 0$, a sliding-window UCB policy plays an
  arm $i$ in rounds with $g_t(i) \ge \Delta$ at most
  $(n/\tau + 1)(6 \log n / \Delta^2 + 1) + \Upsilon \tau + 2$ times on average.
* `dynamicRegret_le`: if moreover every gap is $0$ or at least $\Delta$, the expected dynamic regret
  $\mathbb{E} \sum_{t < n} g_t(A_t)$ is at most $K$ times this bound, with $K$ the number of arms.

**Reading.** The bound on the plays of a bad arm has three parts: the first does not increase and
the second does not decrease with the window length $\tau$, and the third is the constant $2$. Not
claimed: a choice of $\tau$ with its rate, lower bounds, and laws of the rewards that are not
finitely supported.

## References

* A. Garivier and E. Moulines, *On upper-confidence bound policies for switching bandit problems*,
  Algorithmic Learning Theory (ALT 2011), Lecture Notes in Computer Science 6925, Springer, 2011.
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.SlidingWindowUCB

open Finset Real

variable {α ι : Type*} {n : ℕ}

/-- **Reward of an arm in a round.** Let $\alpha$ be a finite set of states, $\iota$ a set of arms
and $r : \alpha \to \iota \to \mathbb{R}$ the rewards. For an outcome
$\omega = (\omega_0, \dots, \omega_{n-1}) \in \alpha^n$, a round $s$ and an arm $i$, the reward of
arm $i$ in round $s$ is $x_s(i) = r(\omega_s)(i)$; for $s \ge n$ it is read as $0$.

Source: introduced here as notation. -/
noncomputable def reward (r : α → ι → ℝ) (ω : Fin n → α) (s : ℕ) (i : ι) : ℝ :=
  if h : s < n then r (ω ⟨s, h⟩) i else 0

/-- **Mean reward of an arm in a round.** Let $\alpha$ be a finite set of states, $q_s$ a law on
$\alpha$ for each round $s < n$ and $r : \alpha \to \iota \to \mathbb{R}$ the rewards. The mean
reward of arm $i$ in round $s < n$ is $m_s(i) = \sum_a q_s(a)\, r(a)(i)$, the mean of $x_s(i)$ when
the state of round $s$ has law $q_s$; for $s \ge n$ it is read as $0$.

Source: introduced here as notation. -/
noncomputable def mean [Fintype α] (q : Fin n → α → ℝ) (r : α → ι → ℝ) (s : ℕ) (i : ι) : ℝ :=
  if h : s < n then ∑ a, q ⟨s, h⟩ a * r a i else 0

-- The probability `∏ t, q t (ω t)` of an outcome `ω` when the states of the rounds are independent
-- and the state of round `t` has law `q t`.
local notation "weight " q:max ω:max => ∏ t, q t (ω t)

/-- **Number of plays of an arm in the window.** For a sequence of arms $a_0, a_1, \dots$, a window
length $\tau$, a round $t$ and an arm $i$, the number $N_t(i)$ of rounds $s$ with
$t - \tau \le s < t$ (and $s \ge 0$) at which $a_s = i$.

Source: the number of plays in the window of the sliding-window UCB policy of A. Garivier and E.
Moulines, *On upper-confidence bound policies for switching bandit problems*, Algorithmic Learning
Theory (ALT 2011), Lecture Notes in Computer Science 6925, Springer, 2011; written here for any
sequence of arms. -/
def windowCount [DecidableEq ι] (τ : ℕ) (a : ℕ → ι) (t : ℕ) (i : ι) : ℕ :=
  ((Ico (t - τ) t).filter fun s => a s = i).card

/-- **Sum of the rewards of an arm in the window.** For rewards $r$, a sequence of arms
$a_0, a_1, \dots$, an outcome $\omega \in \alpha^n$, a window length $\tau$, a round $t$ and an arm
$i$, the sum $S_t(i)$ of the rewards $x_s(i)$ over the rounds $s$ with $t - \tau \le s < t$ at which
$a_s = i$ (a reward of a round $s \ge n$ is read as $0$).

Source: the sum of the rewards in the window of the sliding-window UCB policy of A. Garivier and E.
Moulines, *On upper-confidence bound policies for switching bandit problems*, Algorithmic Learning
Theory (ALT 2011), Lecture Notes in Computer Science 6925, Springer, 2011; written here for any
sequence of arms. -/
noncomputable def windowSum [DecidableEq ι] (τ : ℕ) (r : α → ι → ℝ) (a : ℕ → ι)
    (ω : Fin n → α) (t : ℕ) (i : ι) : ℝ :=
  ∑ s ∈ (Ico (t - τ) t).filter (fun s => a s = i), reward r ω s i

/-- **The sliding-window index.** For rewards $r$, a sequence of arms, an outcome
$\omega \in \alpha^n$, a window length $\tau$, a round $t$ and an arm $i$, with $N_t(i)$ the number
of plays and $S_t(i)$ the sum of the rewards of $i$ in the rounds $s$ with $t - \tau \le s < t$, the
index of $i$ in round $t$ is $+\infty$ if $N_t(i) = 0$ and otherwise
$$\frac{S_t(i)}{N_t(i)} + \sqrt{\frac{3 \log n}{2 N_t(i)}},$$
with $\log$ the natural logarithm and $\log 0 = 0$; it is a value in $\mathbb{R} \cup \{+\infty\}$.

Source: the index of the sliding-window UCB policy of A. Garivier and E. Moulines, *On
upper-confidence bound policies for switching bandit problems*, Algorithmic Learning Theory (ALT
2011), Lecture Notes in Computer Science 6925, Springer, 2011; written here with the bonus
$\sqrt{3 \log n / (2 N_t(i))}$. -/
noncomputable def ucbIndex [DecidableEq ι] (τ : ℕ) (r : α → ι → ℝ) (a : ℕ → ι) (ω : Fin n → α)
    (t : ℕ) (i : ι) : WithTop ℝ :=
  if windowCount τ a t i = 0 then ⊤ else
    ((windowSum τ r a ω t i / windowCount τ a t i +
      √(3 * log n / (2 * windowCount τ a t i)) : ℝ) : WithTop ℝ)

/-- **Sliding-window UCB policies.** A policy maps a round $t$ and an outcome $\omega \in \alpha^n$
to an arm $A_t(\omega)$. It is a sliding-window UCB policy with window length $\tau$ for the rewards
$r$ if

* its arm in round $t$ depends only on the states $\omega_s$ of the rounds $s < t$: it may use
  everything that happened before the round, also the rewards of arms that it did not play, which a
  learner would not see (statements about all these policies are only stronger for it);
* in every round $t$ its arm has the largest index $S_t(i)/N_t(i) + \sqrt{3 \log n / (2 N_t(i))}$
  ($+\infty$ when $N_t(i) = 0$), where $N_t(i)$ and $S_t(i)$ are the number of plays and the sum of
  the rewards of arm $i$ in the rounds $s$ with $t - \tau \le s < t$; ties may be broken by any
  rule.

The conditions are also stated for rounds $t \ge n$, where the rewards are read as $0$.

Source: the sliding-window UCB policy of A. Garivier and E. Moulines, *On upper-confidence bound
policies for switching bandit problems*, Algorithmic Learning Theory (ALT 2011), Lecture Notes in
Computer Science 6925, Springer, 2011; written here as a property of a policy, with the bonus
$\sqrt{3 \log n / (2 N_t(i))}$ and any rule for ties. -/
structure IsSlidingWindowUCB [DecidableEq ι] (τ : ℕ) (r : α → ι → ℝ)
    (A : ℕ → (Fin n → α) → ι) : Prop where
  /-- The arm of round `t` depends only on the states of the rounds before `t`. -/
  causal : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω'
  /-- The arm of round `t` has the largest index. -/
  optimistic : ∀ t ω j,
    ucbIndex τ r (fun s => A s ω) ω t j ≤ ucbIndex τ r (fun s => A s ω) ω t (A t ω)

/-- **Deviation of the rewards of an arm in the window.** For laws $q$, rewards $r$, a policy $A$,
an outcome $\omega$, a window length $\tau$, a round $t$ and an arm $i$, the sum
$D_t(i) = \sum_s (x_s(i) - m_s(i))$ over the rounds $s$ with $t - \tau \le s < t$ at which
$A_s(\omega) = i$; rounds $s \ge n$ add $0$.

Source: introduced here as notation. -/
noncomputable def deviation [Fintype α] [DecidableEq ι] (τ : ℕ) (q : Fin n → α → ℝ)
    (r : α → ι → ℝ) (A : ℕ → (Fin n → α) → ι) (ω : Fin n → α) (t : ℕ) (i : ι) : ℝ :=
  ∑ s ∈ (Ico (t - τ) t).filter (fun s => A s ω = i), (reward r ω s i - mean q r s i)

/-- **Largest mean reward in a round.** For a finite nonempty set $\iota$ of arms, laws $q$ and
rewards $r$, the number $\max_j m_t(j)$; it is $0$ for $t \ge n$.

Source: introduced here as notation. -/
noncomputable def maxMean [Fintype α] [Fintype ι] [Nonempty ι] (q : Fin n → α → ℝ)
    (r : α → ι → ℝ) (t : ℕ) : ℝ :=
  univ.sup' univ_nonempty (mean q r t)

/-- **Gap of an arm in a round.** For a finite nonempty set $\iota$ of arms, laws $q$ and rewards
$r$, the gap of arm $i$ in round $t$ is $\max_j m_t(j) - m_t(i) \ge 0$; it is $0$ for $t \ge n$.

Source: introduced here as notation. -/
noncomputable def gap [Fintype α] [Fintype ι] [Nonempty ι] (q : Fin n → α → ℝ) (r : α → ι → ℝ)
    (t : ℕ) (i : ι) : ℝ :=
  maxMean q r t - mean q r t i

open Classical in
/-- **Number of changes of the means.** For laws $q_0, \dots, q_{n-1}$ and rewards $r$, the number
$\Upsilon$ of rounds $u$ with $1 \le u < n$ at which the vector of the mean rewards changes:
$m_u \ne m_{u-1}$.

Source: the number of changes of a switching bandit problem of A. Garivier and E. Moulines, *On
upper-confidence bound policies for switching bandit problems*, Algorithmic Learning Theory (ALT
2011), Lecture Notes in Computer Science 6925, Springer, 2011; written here for the means of the
laws $q_u$. -/
noncomputable def changes [Fintype α] (q : Fin n → α → ℝ) (r : α → ι → ℝ) : ℕ :=
  ((Ico 1 n).filter fun u => mean q r u ≠ mean q r (u - 1)).card

/-- **An arm of largest index.** For a finite nonempty set $\iota$ of arms, rewards $r$, a sequence
of arms $a$ (those of the earlier rounds), an outcome $\omega$, a window length $\tau$ and a round
$t$, a fixed arm whose sliding-window index in round $t$ is the largest.

Source: the arm chosen by the sliding-window UCB policy of A. Garivier and E. Moulines, *On
upper-confidence bound policies for switching bandit problems*, Algorithmic Learning Theory (ALT
2011), Lecture Notes in Computer Science 6925, Springer, 2011; written here with the bonus $\sqrt{3
\log n / (2 N_t(i))}$ and a fixed choice among the arms of largest index. -/
noncomputable def ucbChoice [Fintype ι] [DecidableEq ι] [Nonempty ι] (τ : ℕ) (r : α → ι → ℝ)
    (a : ℕ → ι) (ω : Fin n → α) (t : ℕ) : ι :=
  Classical.choose (exists_max_image univ (ucbIndex τ r a ω t) univ_nonempty)

/-- **Arms played before a round.** For a finite nonempty set $\iota$ of arms, rewards $r$, an
outcome $\omega$ and a window length $\tau$, the sequence whose entries at the rounds $s < t$ are
the arms of largest sliding-window index chosen in these rounds from the arms of the rounds before
them; its other entries are a fixed arm.

Source: introduced here as notation. -/
noncomputable def ucbHistory [Fintype ι] [DecidableEq ι] [Nonempty ι] (τ : ℕ) (r : α → ι → ℝ)
    (ω : Fin n → α) : ℕ → ℕ → ι
  | 0 => fun _ => Classical.arbitrary ι
  | t + 1 => Function.update (ucbHistory τ r ω t) t (ucbChoice τ r (ucbHistory τ r ω t) ω t)

/-- **The sliding-window UCB policy.** For a finite nonempty set $\iota$ of arms, rewards $r$ and a
window length $\tau$, the policy that plays in round $t$ an arm of largest index
$S_t(i)/N_t(i) + \sqrt{3 \log n / (2 N_t(i))}$ ($+\infty$ when $N_t(i) = 0$), computed from the arms
it played and the rewards of the rounds $s$ with $t - \tau \le s < t$, with a fixed choice among the
arms of largest index.

Source: the sliding-window UCB policy of A. Garivier and E. Moulines, *On upper-confidence bound
policies for switching bandit problems*, Algorithmic Learning Theory (ALT 2011), Lecture Notes in
Computer Science 6925, Springer, 2011; written here with the bonus $\sqrt{3 \log n / (2 N_t(i))}$
and a fixed choice for ties. -/
noncomputable def slidingWindowUCB [Fintype ι] [DecidableEq ι] [Nonempty ι] (τ : ℕ)
    (r : α → ι → ℝ) (t : ℕ) (ω : Fin n → α) : ι :=
  ucbChoice τ r (ucbHistory τ r ω t) ω t

/-! ### The policy -/

-- Outcomes that agree before round `t` give the same rewards before round `t`.
private theorem reward_congr {r : α → ι → ℝ} {ω ω' : Fin n → α} {t : ℕ}
    (h : ∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) {s : ℕ} (hs : s < t) (i : ι) :
    reward r ω s i = reward r ω' s i := by
  unfold reward
  split_ifs with hsn
  · rw [h ⟨s, hsn⟩ hs]
  · rfl

-- The index of round `t` uses only the arms and the rewards of the rounds before `t`.
private theorem ucbIndex_congr [DecidableEq ι] {τ : ℕ} {r : α → ι → ℝ} {a a' : ℕ → ι}
    {ω ω' : Fin n → α}
    {t : ℕ} (ha : ∀ s < t, a s = a' s) (hω : ∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) (i : ι) :
    ucbIndex τ r a ω t i = ucbIndex τ r a' ω' t i := by
  have hF : (Ico (t - τ) t).filter (fun s => a s = i) =
      (Ico (t - τ) t).filter (fun s => a' s = i) :=
    filter_congr fun s hs => by rw [ha s (mem_Ico.1 hs).2]
  have hN : windowCount τ a t i = windowCount τ a' t i := by
    simp only [windowCount, hF]
  have hS : windowSum τ r a ω t i = windowSum τ r a' ω' t i := by
    simp only [windowSum, hF]
    exact sum_congr rfl fun s hs =>
      reward_congr hω (mem_Ico.1 (mem_filter.1 hs).1).2 i
  simp only [ucbIndex, hN, hS]

-- Two maximizers chosen for equal functions are equal.
private theorem choose_congr [Fintype ι] {f g : ι → WithTop ℝ} (h : f = g)
    (hf : ∃ x ∈ (univ : Finset ι), ∀ x' ∈ univ, f x' ≤ f x)
    (hg : ∃ x ∈ (univ : Finset ι), ∀ x' ∈ univ, g x' ≤ g x) :
    Classical.choose hf = Classical.choose hg := by
  subst h; rfl

-- The history holds the arms played before.
private theorem ucbHistory_eq [Fintype ι] [DecidableEq ι] [Nonempty ι] (τ : ℕ) (r : α → ι → ℝ)
    (ω : Fin n → α) :
    ∀ t s, s < t → ucbHistory τ r ω t s = slidingWindowUCB τ r s ω := by
  intro t
  induction t with
  | zero => intro s hs; omega
  | succ t ih =>
    intro s hs
    simp only [ucbHistory]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
    · rw [Function.update_of_ne (by omega), ih s h]
    · rw [Function.update_self]; rfl

-- Outcomes that agree before round `t` give the same history.
private theorem ucbHistory_congr [Fintype ι] [DecidableEq ι] [Nonempty ι] (τ : ℕ) (r : α → ι → ℝ)
    {ω ω' : Fin n → α} :
    ∀ t, (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → ucbHistory τ r ω t = ucbHistory τ r ω' t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    have h' : ∀ s : Fin n, (s : ℕ) < t → ω s = ω' s := fun s hs => h s (by omega)
    have hH := ih h'
    simp only [ucbHistory, hH]
    congr 1
    unfold ucbChoice
    exact choose_congr (funext fun i => ucbIndex_congr (fun _ _ => rfl) h' i) _ _

/-- **The sliding-window UCB policy is a sliding-window UCB policy: its arm in round $t$ depends
only on the states of the rounds before $t$ and has the largest index.** Let $\iota$ be a finite
nonempty set of arms, $\alpha$ a finite set of states, $r : \alpha \to \iota \to \mathbb{R}$ the
rewards, $n$ a number of rounds and $\tau$ a window length. The policy that plays in round $t$ an
arm of largest index $S_t(i)/N_t(i) + \sqrt{3 \log n / (2 N_t(i))}$ ($+\infty$ when $N_t(i) = 0$),
where $N_t(i)$ and $S_t(i)$ are the number of plays and the sum of the rewards of arm $i$ in the
rounds $s$ with $t - \tau \le s < t$, ties broken by a fixed choice, satisfies both conditions of a
sliding-window UCB policy: its arm in round $t$ depends only on the states of the rounds before $t$,
and it has the largest index. So at least one sliding-window UCB policy exists.

Source: derived here, with its proof, for the sliding-window UCB policy of A. Garivier and E.
Moulines, *On upper-confidence bound policies for switching bandit problems*, Algorithmic Learning
Theory (ALT 2011), Lecture Notes in Computer Science 6925, Springer, 2011, written here with the
bonus $\sqrt{3 \log n / (2 N_t(i))}$ and a fixed choice for ties. -/
theorem isSlidingWindowUCB_slidingWindowUCB [Fintype ι] [DecidableEq ι] [Nonempty ι] (τ : ℕ)
    (r : α → ι → ℝ) :
    IsSlidingWindowUCB τ r (slidingWindowUCB (n := n) τ r) := by
  refine ⟨fun t ω ω' h => ?_, fun t ω j => ?_⟩
  · simp only [slidingWindowUCB, ucbHistory_congr τ r t h]
    unfold ucbChoice
    exact choose_congr (funext fun i => ucbIndex_congr (fun _ _ => rfl) h i) _ _
  · have hidx : ∀ i, ucbIndex τ r (fun s => slidingWindowUCB τ r s ω) ω t i =
        ucbIndex τ r (ucbHistory τ r ω t) ω t i := fun i =>
      ucbIndex_congr (fun s hs => (ucbHistory_eq τ r ω t s hs).symm) (fun _ _ => rfl) i
    rw [hidx, hidx]
    have hspec := Classical.choose_spec
      (exists_max_image univ (ucbIndex τ r (ucbHistory τ r ω t) ω t) univ_nonempty)
    exact hspec.2 j (mem_univ j)

/-! ### The probability model -/

/-- **Under nonnegative laws, the probability of an outcome is nonnegative.** For functions
$q_t : \alpha \to \mathbb{R}$ with nonnegative values, $t < n$, and an outcome
$\omega \in \alpha^n$, the product $\prod_t q_t(\omega_t)$ is nonnegative.

Source: derived here. -/
theorem weight_nonneg {q : Fin n → α → ℝ} (hq0 : ∀ t a, 0 ≤ q t a) (ω : Fin n → α) :
    0 ≤ weight q ω :=
  prod_nonneg fun t _ => hq0 t (ω t)

/-- **Under laws that add up to 1, the probabilities of the outcomes add up to 1.** For a finite
set $\alpha$ and functions $q_t : \alpha \to \mathbb{R}$ with $\sum_a q_t(a) = 1$ for every round
$t < n$, the products $\prod_t q_t(\omega_t)$ over all outcomes $\omega \in \alpha^n$ add up to
$1$.

Source: derived here. -/
theorem sum_weight [Fintype α] {q : Fin n → α → ℝ} (hq1 : ∀ t, ∑ a, q t a = 1) :
    ∑ ω : Fin n → α, weight q ω = 1 := by
  rw [← Fintype.prod_sum (fun t a => q t a)]
  simp [hq1]

/-- **Averaging over the state of one round, for laws that add up to 1 and a function that sees
that state only through its last argument.** For a finite set $\alpha$, functions
$q_t : \alpha \to \mathbb{R}$ with $\sum_a q_t(a) = 1$, a round $s < n$ and a function
$\varphi(\omega, a)$ that does not change when the state $\omega_s$ changes, the sum over the
outcomes $\omega$ of $\prod_t q_t(\omega_t)\, \varphi(\omega, \omega_s)$ equals the sum over the
outcomes of $\prod_t q_t(\omega_t) \sum_a q_s(a)\, \varphi(\omega, a)$.

Source: derived here. -/
theorem sum_weight_mul_avg [Fintype α] {q : Fin n → α → ℝ} (hq1 : ∀ t, ∑ a, q t a = 1)
    (s : Fin n)
    (φ : (Fin n → α) → α → ℝ) (hφ : ∀ ω a b, φ (Function.update ω s b) a = φ ω a) :
    ∑ ω, weight q ω * φ ω (ω s) = ∑ ω, weight q ω * ∑ a, q s a * φ ω a := by
  classical
  have hw : ∀ (ω : Fin n → α) a,
      weight q (Function.update ω s a) * q s (ω s) = weight q ω * q s a := by
    intro ω a
    rw [← mul_prod_erase univ _ (mem_univ s),
      ← mul_prod_erase univ (fun t => q t (ω t)) (mem_univ s), Function.update_self]
    have : ∏ t ∈ univ.erase s, q t (Function.update ω s a t) =
        ∏ t ∈ univ.erase s, q t (ω t) :=
      prod_congr rfl fun t ht => by rw [Function.update_of_ne (ne_of_mem_erase ht)]
    rw [this]; ring
  let e : (Fin n → α) × α → (Fin n → α) × α := fun p => (Function.update p.1 s p.2, p.1 s)
  have he : Function.Involutive e := by
    intro p
    simp only [e, Function.update_idem, Function.update_self, Function.update_eq_self]
  have h1 : ∑ ω, weight q ω * φ ω (ω s) =
      ∑ p : (Fin n → α) × α, weight q p.1 * φ p.1 (p.1 s) * q s p.2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [← mul_sum, hq1, mul_one]
  have h2 : ∑ ω, weight q ω * ∑ a, q s a * φ ω a =
      ∑ p : (Fin n → α) × α, weight q p.1 * q s p.2 * φ p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [h1, h2, ← Equiv.sum_comp (he.toPerm e)]
  refine sum_congr rfl fun p _ => ?_
  simp only [Function.Involutive.coe_toPerm, e, Function.update_self, hφ]
  rw [mul_right_comm, hw]

/-- **Hoeffding's lemma for a finite law: for a law on a finite set and a function with values in
[0, 1], the mean of exp(λ(f − m)) is at most exp(λ²/8), with m the mean of f.** For a finite set
$\alpha$, nonnegative $q : \alpha \to \mathbb{R}$ with $\sum_a q(a) = 1$, $f : \alpha \to [0, 1]$
and a real number $\lambda$, $\sum_a q(a)\, e^{\lambda (f(a) - m)} \le e^{\lambda^2/8}$ with
$m = \sum_b q(b) f(b)$; it is Mathlib's Hoeffding lemma written for a finite law.

Source: derived here. -/
theorem sum_mul_exp_le [Fintype α] {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1)
    {f : α → ℝ} (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) (l : ℝ) :
    ∑ a, q a * exp (l * (f a - ∑ b, q b * f b)) ≤ exp (l ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hsum : ∑ a, ENNReal.ofReal (q a) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hq0 a, hq1, ENNReal.ofReal_one]
  let p : PMF α := PMF.ofFintype (fun a => ENNReal.ofReal (q a)) hsum
  have hint : ∀ g : α → ℝ, ∫ a, g a ∂p.toMeasure = ∑ a, q a * g a := by
    intro g
    rw [PMF.integral_eq_sum]
    refine sum_congr rfl fun a _ => ?_
    simp [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq0 a), smul_eq_mul]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) (X := f)
    (Measurable.of_discrete).aemeasurable (MeasureTheory.ae_of_all _ hf)).mgf_le l
  rw [ProbabilityTheory.mgf, hint, hint] at h
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by norm_num
  rw [hc] at h
  calc ∑ a, q a * exp (l * (f a - ∑ b, q b * f b)) ≤ exp (1 / 4 * l ^ 2 / 2) := by
        convert h using 3
    _ = exp (l ^ 2 / 8) := by ring_nf

/-! ### Deviations in a window -/

/-- **For a policy whose arm in a round depends only on the earlier rounds, changing the state of a
round u changes neither the arms of the rounds up to u nor the rewards of the rounds before u.**
Let $A$ be a policy whose arm in round $t$ depends only on the states of the rounds before $t$, let
$u < n$, $\omega \in \alpha^n$ and $b \in \alpha$, and let $\omega'$ be $\omega$ with the state of
round $u$ replaced by $b$. Then $A_s(\omega') = A_s(\omega)$ for every $s \le u$, and the rewards
of every arm in the rounds $s < u$ are the same under $\omega'$ and $\omega$.

Source: derived here. -/
theorem update_facts {r : α → ι → ℝ} {A : ℕ → (Fin n → α) → ι}
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω') {u : ℕ}
    (hu : u < n) (ω : Fin n → α) (b : α) :
    (∀ s ≤ u, A s (Function.update ω ⟨u, hu⟩ b) = A s ω) ∧
      ∀ s < u, ∀ i, reward r (Function.update ω ⟨u, hu⟩ b) s i = reward r ω s i := by
  refine ⟨fun s hs => hA s _ _ fun s' hs' => ?_, fun s hs i => ?_⟩
  · exact Function.update_of_ne (fun h => by rw [h] at hs'; simp at hs'; omega) _ _
  · unfold reward
    split_ifs with hsn
    · rw [Function.update_of_ne]
      intro h
      rw [Fin.ext_iff] at h
      simp at h
      omega
    · rfl

-- The exponential supermartingale: for every real `l`, the mean of
-- `exp (∑ (l (x_s(i) - m_s(i)) - l² / 8))` over the rounds `s` of `[lo, u)` at which `i` is played
-- is at most `1`.
private theorem sum_weight_exp_le [Fintype α] [DecidableEq ι] {q : Fin n → α → ℝ}
    (hq0 : ∀ t a, 0 ≤ q t a)
    (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ} (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1)
    {A : ℕ → (Fin n → α) → ι}
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω') (lo : ℕ) (i : ι)
    (l : ℝ) : ∀ u, ∑ ω, weight q ω *
      exp (∑ s ∈ (Ico lo u).filter (fun s => A s ω = i),
        (l * (reward r ω s i - mean q r s i) - l ^ 2 / 8)) ≤ 1 := by
  set G : ℕ → (Fin n → α) → ℝ := fun u ω => exp (∑ s ∈ (Ico lo u).filter (fun s => A s ω = i),
    (l * (reward r ω s i - mean q r s i) - l ^ 2 / 8)) with hG
  have hGpos : ∀ u ω, 0 ≤ G u ω := fun u ω => (exp_pos _).le
  -- one round multiplies `G` by a factor
  have hstep : ∀ u ω, lo ≤ u → G (u + 1) ω = G u ω *
      (if A u ω = i then exp (l * (reward r ω u i - mean q r u i) - l ^ 2 / 8) else 1) := by
    intro u ω hlo
    simp only [hG]
    rw [Nat.Ico_succ_right_eq_insert_Ico hlo, filter_insert]
    split_ifs with hAu
    · rw [sum_insert (by simp), exp_add]; ring
    · rw [mul_one]
  intro u
  induction u with
  | zero => simp [sum_weight hq1]
  | succ u ih =>
    change ∑ ω, weight q ω * G (u + 1) ω ≤ 1
    by_cases hlo : lo ≤ u
    swap
    · have : Ico lo (u + 1) = ∅ := Ico_eq_empty (by omega)
      simp only [hG, this, filter_empty, sum_empty, exp_zero, mul_one, sum_weight hq1, le_refl]
    by_cases hu : u < n
    · -- average over the state of round `u`
      set φ : (Fin n → α) → α → ℝ := fun ω a => G u ω *
        (if A u ω = i then exp (l * (r a i - mean q r u i) - l ^ 2 / 8) else 1) with hφ
      have hGφ : ∀ ω, G (u + 1) ω = φ ω (ω ⟨u, hu⟩) := by
        intro ω
        rw [hstep u ω hlo]
        simp only [hφ, reward, hu, ↓reduceDIte]
      have hinv : ∀ ω a b, φ (Function.update ω ⟨u, hu⟩ b) a = φ ω a := by
        intro ω a b
        obtain ⟨hA', hr'⟩ := update_facts (r := r) hA hu ω b
        simp only [hφ, hG, hA' u le_rfl]
        congr 2
        have hF : (Ico lo u).filter (fun s => A s (Function.update ω ⟨u, hu⟩ b) = i) =
            (Ico lo u).filter (fun s => A s ω = i) :=
          filter_congr fun s hs => by rw [hA' s (mem_Ico.1 hs).2.le]
        rw [hF]
        exact sum_congr rfl fun s hs => by
          rw [hr' s (mem_Ico.1 (mem_filter.1 hs).1).2 i]
      have havg : ∀ ω, ∑ a, q ⟨u, hu⟩ a * φ ω a ≤ G u ω := by
        intro ω
        simp only [hφ]
        split_ifs with hAu
        · have hm : mean q r u i = ∑ b, q ⟨u, hu⟩ b * r b i := by
            simp only [mean, hu, ↓reduceDIte]
          have hH := sum_mul_exp_le (hq0 ⟨u, hu⟩) (hq1 ⟨u, hu⟩) (fun a => hr a i) l
          rw [← hm] at hH
          have e : ∀ a, q ⟨u, hu⟩ a * (G u ω * exp (l * (r a i - mean q r u i) - l ^ 2 / 8)) =
              G u ω * exp (-(l ^ 2 / 8)) * (q ⟨u, hu⟩ a * exp (l * (r a i - mean q r u i))) := by
            intro a; rw [sub_eq_add_neg, exp_add]; ring
          rw [sum_congr rfl fun a _ => e a, ← mul_sum]
          calc G u ω * exp (-(l ^ 2 / 8)) * ∑ a, q ⟨u, hu⟩ a * exp (l * (r a i - mean q r u i))
              ≤ G u ω * exp (-(l ^ 2 / 8)) * exp (l ^ 2 / 8) :=
                mul_le_mul_of_nonneg_left hH (mul_nonneg (hGpos u ω) (exp_pos _).le)
            _ = G u ω := by rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        · rw [← sum_mul, hq1, one_mul, mul_one]
      calc ∑ ω, weight q ω * G (u + 1) ω = ∑ ω, weight q ω * φ ω (ω ⟨u, hu⟩) :=
            sum_congr rfl fun ω _ => by rw [hGφ]
        _ = ∑ ω, weight q ω * ∑ a, q ⟨u, hu⟩ a * φ ω a := sum_weight_mul_avg hq1 _ φ hinv
        _ ≤ ∑ ω, weight q ω * G u ω :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (havg ω) (weight_nonneg hq0 ω)
        _ ≤ 1 := ih
    · -- beyond the horizon the factor is at most `1`
      have hle : ∀ ω, G (u + 1) ω ≤ G u ω := by
        intro ω
        rw [hstep u ω hlo]
        have hz : reward r ω u i - mean q r u i = 0 := by
          simp only [reward, mean, hu, ↓reduceDIte, sub_self]
        split_ifs
        · rw [hz, mul_zero, zero_sub]
          exact mul_le_of_le_one_right (hGpos u ω) (exp_le_one_iff.2 (by nlinarith [sq_nonneg l]))
        · rw [mul_one]
      exact (sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hle ω) (weight_nonneg hq0 ω)).trans ih

-- One tail for one number of plays: `P(N = k, ε ≤ σ D) ≤ n⁻³` with `ε = √(3 k log n / 2)`.
private theorem tail_le [Fintype α] [DecidableEq ι] {q : Fin n → α → ℝ} (hq0 : ∀ t a, 0 ≤ q t a)
    (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ} (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1)
    {A : ℕ → (Fin n → α) → ι}
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω') (hn : 1 ≤ n)
    (τ t : ℕ) (i : ι) {k : ℕ} (hk : 1 ≤ k) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    ∑ ω, weight q ω * (if windowCount τ (fun s => A s ω) t i = k ∧
        √(3 * k * log n / 2) ≤ σ * deviation τ q r A ω t i then 1 else 0) ≤ 1 / n ^ 3 := by
  set ε := √(3 * k * log n / 2) with hεdef
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hε2 : ε ^ 2 = 3 * k * log n / 2 := sq_sqrt (by positivity)
  have hε0 : 0 ≤ ε := sqrt_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set l := σ * (4 * ε / k) with hl
  have hsm := sum_weight_exp_le hq0 hq1 hr hA (t - τ) i l t
  have hsumF : ∀ ω, ∑ s ∈ (Ico (t - τ) t).filter (fun s => A s ω = i),
      (l * (reward r ω s i - mean q r s i) - l ^ 2 / 8) =
        l * deviation τ q r A ω t i - l ^ 2 / 8 * windowCount τ (fun s => A s ω) t i := by
    intro ω
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, deviation, windowCount]
    ring
  have hn3 : exp (3 * log n) = (n : ℝ) ^ 3 := by
    rw [show (3 : ℝ) * log n = log ((n : ℝ) ^ 3) by rw [log_pow]; norm_num, exp_log (by positivity)]
  have hpt : ∀ ω, (if windowCount τ (fun s => A s ω) t i = k ∧
      ε ≤ σ * deviation τ q r A ω t i then (1 : ℝ) else 0) ≤
      exp (∑ s ∈ (Ico (t - τ) t).filter (fun s => A s ω = i),
        (l * (reward r ω s i - mean q r s i) - l ^ 2 / 8)) / n ^ 3 := by
    intro ω
    split_ifs with hE
    · rw [le_div_iff₀ (by positivity), one_mul, ← hn3, hsumF, hE.1]
      apply exp_le_exp.2
      have h1 : l * deviation τ q r A ω t i = 4 * ε / k * (σ * deviation τ q r A ω t i) := by
        rw [hl]; ring
      have h2 : 4 * ε / k * ε ≤ 4 * ε / k * (σ * deviation τ q r A ω t i) :=
        mul_le_mul_of_nonneg_left hE.2 (by positivity)
      have h3 : l ^ 2 / 8 * k = 2 * ε ^ 2 / k := by
        rw [hl, mul_pow, hσ]; field_simp; ring
      have h4 : 4 * ε / k * ε - 2 * ε ^ 2 / k = 3 * log n := by
        rw [show 4 * ε / k * ε - 2 * ε ^ 2 / k = 2 * ε ^ 2 / k by ring, hε2]
        field_simp
      linarith
    · positivity
  calc ∑ ω, weight q ω * (if windowCount τ (fun s => A s ω) t i = k ∧
        ε ≤ σ * deviation τ q r A ω t i then 1 else 0)
      ≤ ∑ ω, weight q ω * (exp (∑ s ∈ (Ico (t - τ) t).filter (fun s => A s ω = i),
          (l * (reward r ω s i - mean q r s i) - l ^ 2 / 8)) / n ^ 3) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (weight_nonneg hq0 ω)
    _ = (∑ ω, weight q ω * exp (∑ s ∈ (Ico (t - τ) t).filter (fun s => A s ω = i),
          (l * (reward r ω s i - mean q r s i) - l ^ 2 / 8))) / n ^ 3 := by
        rw [sum_div]; exact sum_congr rfl fun ω _ => by ring
    _ ≤ 1 / n ^ 3 := div_le_div_of_nonneg_right hsm (by positivity)

/-- **For every policy whose arm in a round depends only on the earlier rounds, the rewards of an
arm in a window of $\tau$ rounds deviate from their means by at least $\sqrt{3 N \log n / 2}$, with
$N \ge 1$ the number of plays of the arm in the window, with probability at most
$2 \min(\tau, t) / n^3$, for $n \ge 1$ rounds and rewards in $[0, 1]$.** Let $\alpha$ be a finite
set of states, $\iota$ a set of arms, $r : \alpha \to \iota \to [0, 1]$ the rewards and $n \ge 1$.
The states $\omega_0, \dots, \omega_{n-1}$ of the rounds are independent, the state of round $s$
with law $q_s$; the reward of arm $i$ in round $s$ is $x_s(i) = r(\omega_s)(i)$, with mean $m_s(i)$
(both read as $0$ for $s \ge n$). Let $A$ be a policy whose arm $A_s$ in round $s$ depends only on
the states of the rounds before $s$. For a window length $\tau$, a round $t$ and an arm $i$, let
$N_t(i)$ be the number of rounds $s$ with $t - \tau \le s < t$ at which $A_s = i$, and
$D_t(i) = \sum_s (x_s(i) - m_s(i))$ over these rounds. Then
$$\Pr\Big(N_t(i) \ge 1 \text{ and } |D_t(i)| \ge \sqrt{3 N_t(i) \log n / 2}\Big) \le
\frac{2 \min(\tau, t)}{n^3},$$
with $\log$ the natural logarithm.

Source: deviation bounds of this form for sliding windows are from A. Garivier and E. Moulines, *On
upper-confidence bound policies for switching bandit problems*, Algorithmic Learning Theory (ALT
2011), Lecture Notes in Computer Science 6925, Springer, 2011, in substance. Hoeffding's lemma is
Mathlib's. Derived here: the constant and the union over the number of plays in the window. -/
theorem deviation_prob_le [Fintype α] [DecidableEq ι] {q : Fin n → α → ℝ} (hq0 : ∀ t a, 0 ≤ q t a)
    (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ} (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1)
    {A : ℕ → (Fin n → α) → ι}
    (hA : ∀ t ω ω', (∀ s : Fin n, (s : ℕ) < t → ω s = ω' s) → A t ω = A t ω') (hn : 1 ≤ n)
    (τ t : ℕ) (i : ι) :
    ∑ ω, weight q ω * (if 1 ≤ windowCount τ (fun s => A s ω) t i ∧
        √(3 * windowCount τ (fun s => A s ω) t i * log n / 2) ≤ |deviation τ q r A ω t i|
      then 1 else 0) ≤ 2 * min τ t / n ^ 3 := by
  set M := min τ t
  have hN : ∀ ω, windowCount τ (fun s => A s ω) t i ≤ M := by
    intro ω
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  -- one number of plays at a time, and both signs
  have hk : ∀ k, 1 ≤ k → ∑ ω, weight q ω * (if windowCount τ (fun s => A s ω) t i = k ∧
      √(3 * k * log n / 2) ≤ |deviation τ q r A ω t i| then 1 else 0) ≤ 2 / n ^ 3 := by
    intro k hk
    have h1 := tail_le hq0 hq1 hr hA hn τ t i hk (σ := 1) (by norm_num)
    have h2 := tail_le hq0 hq1 hr hA hn τ t i hk (σ := -1) (by norm_num)
    calc ∑ ω, weight q ω * (if windowCount τ (fun s => A s ω) t i = k ∧
          √(3 * k * log n / 2) ≤ |deviation τ q r A ω t i| then 1 else 0)
        ≤ ∑ ω, (weight q ω * (if windowCount τ (fun s => A s ω) t i = k ∧
              √(3 * k * log n / 2) ≤ 1 * deviation τ q r A ω t i then 1 else 0) +
            weight q ω * (if windowCount τ (fun s => A s ω) t i = k ∧
              √(3 * k * log n / 2) ≤ -1 * deviation τ q r A ω t i then 1 else 0)) := by
          refine sum_le_sum fun ω _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hq0 ω)
          by_cases h0 : windowCount τ (fun s => A s ω) t i = k ∧
              √(3 * k * log n / 2) ≤ |deviation τ q r A ω t i|
          · rw [ite_eq_left h0]
            rcases le_abs'.1 h0.2 with h' | h'
            · have h2 : windowCount τ (fun s => A s ω) t i = k ∧
                  √(3 * k * log n / 2) ≤ -1 * deviation τ q r A ω t i := ⟨h0.1, by linarith⟩
              rw [ite_eq_left h2]
              exact le_add_of_nonneg_left (by positivity)
            · have h1 : windowCount τ (fun s => A s ω) t i = k ∧
                  √(3 * k * log n / 2) ≤ 1 * deviation τ q r A ω t i := ⟨h0.1, by linarith⟩
              rw [ite_eq_left h1]
              exact le_add_of_nonneg_right (by positivity)
          · rw [ite_eq_right h0]
            positivity
      _ ≤ 1 / n ^ 3 + 1 / n ^ 3 := by rw [sum_add_distrib]; exact add_le_add h1 h2
      _ = 2 / n ^ 3 := by ring
  calc ∑ ω, weight q ω * (if 1 ≤ windowCount τ (fun s => A s ω) t i ∧
        √(3 * windowCount τ (fun s => A s ω) t i * log n / 2) ≤ |deviation τ q r A ω t i|
        then 1 else 0)
      ≤ ∑ ω, weight q ω * ∑ k ∈ Icc 1 M, (if windowCount τ (fun s => A s ω) t i = k ∧
          √(3 * k * log n / 2) ≤ |deviation τ q r A ω t i| then 1 else 0) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hq0 ω)
        split_ifs with hE
        · refine le_trans (le_of_eq ?_) (single_le_sum (f := fun k => if windowCount τ
            (fun s => A s ω) t i = k ∧ √(3 * k * log n / 2) ≤ |deviation τ q r A ω t i|
            then (1 : ℝ) else 0) (fun k _ => by positivity) (mem_Icc.2 ⟨hE.1, hN ω⟩))
          exact (ite_eq_left ⟨rfl, hE.2⟩).symm
        · exact sum_nonneg fun k _ => by positivity
    _ = ∑ k ∈ Icc 1 M, ∑ ω, weight q ω * (if windowCount τ (fun s => A s ω) t i = k ∧
          √(3 * k * log n / 2) ≤ |deviation τ q r A ω t i| then 1 else 0) := by
        simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ k ∈ Icc 1 M, (2 / (n : ℝ) ^ 3) :=
        sum_le_sum fun k hk' => hk k (mem_Icc.1 hk').1
    _ = 2 * M / n ^ 3 := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

/-! ### Plays of a bad arm -/

-- Few plays with a small count: in each stretch of `τ` consecutive rounds, the plays of `i` made
-- while `i` has fewer than `ℓ` plays in the window number at most `ℓ + 1`.
private theorem small_count_le [DecidableEq ι] (a : ℕ → ι) {τ : ℕ} (hτ : 1 ≤ τ) (i : ι) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ)
    (n : ℕ) : (((range n).filter fun t => a t = i ∧ (windowCount τ a t i : ℝ) < ℓ).card : ℝ) ≤
      (n / τ + 1) * (ℓ + 1) := by
  set T : ℕ → Finset ℕ := fun b => (Ico (b * τ) (b * τ + τ)).filter
    (fun t => a t = i ∧ (windowCount τ a t i : ℝ) < ℓ) with hTdef
  have hT : ∀ b, ((T b).card : ℝ) ≤ ℓ + 1 := by
    intro b
    rcases (T b).eq_empty_or_nonempty with h | h
    · rw [h, card_empty, Nat.cast_zero]; linarith
    · obtain ⟨m, hm, hmax⟩ : ∃ m ∈ T b, ∀ s ∈ T b, s ≤ m :=
        ⟨_, (T b).max'_mem h, fun s hs => (T b).le_max' s hs⟩
      have hmT := mem_filter.1 hm
      rw [mem_Ico] at hmT
      have hsub : (T b).erase m ⊆ (Ico (m - τ) m).filter (fun s => a s = i) := by
        intro s hs
        have hsm : s ≠ m := ne_of_mem_erase hs
        have hsT := mem_filter.1 (mem_of_mem_erase hs)
        have hle : s ≤ m := hmax s (mem_of_mem_erase hs)
        rw [mem_Ico] at hsT
        rw [mem_filter, mem_Ico]
        exact ⟨⟨by omega, by omega⟩, hsT.2.1⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem hm] at hc
      have hlt : (windowCount τ a m i : ℝ) < ℓ := hmT.2.2
      have hc' : (T b).card ≤ windowCount τ a m i + 1 := by
        unfold windowCount; omega
      have : ((T b).card : ℝ) ≤ windowCount τ a m i + 1 := by exact_mod_cast hc'
      linarith
  have hcover : (range n).filter (fun t => a t = i ∧ (windowCount τ a t i : ℝ) < ℓ) ⊆
      (range (n / τ + 1)).biUnion T := by
    intro t ht
    rw [mem_filter, mem_range] at ht
    rw [mem_biUnion]
    refine ⟨t / τ, mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.le)), ?_⟩
    simp only [hTdef, mem_filter, mem_Ico]
    exact ⟨⟨Nat.div_mul_le_self t τ, Nat.lt_div_mul_add (by omega)⟩, ht.2⟩
  have hdiv : (((n / τ : ℕ) : ℝ)) ≤ (n : ℝ) / τ := Nat.cast_div_le
  calc (((range n).filter fun t => a t = i ∧ (windowCount τ a t i : ℝ) < ℓ).card : ℝ)
      ≤ ((range (n / τ + 1)).biUnion T).card := by exact_mod_cast card_le_card hcover
    _ ≤ ∑ b ∈ range (n / τ + 1), ((T b).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ b ∈ range (n / τ + 1), (ℓ + 1) := sum_le_sum fun b _ => hT b
    _ = ((n / τ : ℕ) + 1 : ℝ) * (ℓ + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (n / τ + 1) * (ℓ + 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

-- Without a change in `(s, s + d]` the means of rounds `s` and `s + d` agree.
private theorem mean_eq_of_no_change [Fintype α] {q : Fin n → α → ℝ} {r : α → ι → ℝ} (s : ℕ) :
    ∀ d, (∀ u, s < u → u ≤ s + d → mean q r u = mean q r (u - 1)) →
      mean q r (s + d) = mean q r s := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro h
    rw [← add_assoc, h (s + d + 1) (by omega) le_rfl, Nat.add_sub_cancel]
    exact ih fun u hu hu' => h u hu (by omega)

open Classical in
-- At most `Υ τ` rounds see a change of the means in their window.
private theorem unclean_count_le [Fintype α] (q : Fin n → α → ℝ) (r : α → ι → ℝ) (τ : ℕ) :
    ((range n).filter fun t => ¬ ∀ s ∈ Ico (t - τ) t, mean q r s = mean q r t).card ≤
      changes q r * τ := by
  set C := (Ico 1 n).filter fun u => mean q r u ≠ mean q r (u - 1) with hC
  have hsub : (range n).filter (fun t => ¬ ∀ s ∈ Ico (t - τ) t, mean q r s = mean q r t) ⊆
      C.biUnion fun u => Ico u (u + τ) := by
    intro t ht
    rw [mem_filter, mem_range] at ht
    obtain ⟨htn, hnc⟩ := ht
    push Not at hnc
    obtain ⟨s, hs, hne⟩ := hnc
    rw [mem_Ico] at hs
    have hex : ∃ u, s < u ∧ u ≤ t ∧ mean q r u ≠ mean q r (u - 1) := by
      by_contra hno
      push Not at hno
      have := mean_eq_of_no_change s (t - s) fun u hu hu' => hno u hu (by omega)
      rw [Nat.add_sub_cancel' hs.2.le] at this
      exact hne this.symm
    obtain ⟨u, hsu, hut, hu⟩ := hex
    rw [mem_biUnion]
    refine ⟨u, ?_, ?_⟩
    · rw [hC, mem_filter, mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hu⟩
    · rw [mem_Ico]; omega
  calc ((range n).filter fun t => ¬ ∀ s ∈ Ico (t - τ) t, mean q r s = mean q r t).card
      ≤ (C.biUnion fun u => Ico u (u + τ)).card := card_le_card hsub
    _ ≤ ∑ u ∈ C, (Ico u (u + τ)).card := card_biUnion_le
    _ = changes q r * τ := by
        simp only [Nat.card_Ico, Nat.add_sub_cancel_left, sum_const, smul_eq_mul, changes, hC]

-- `√(3 N L / 2) = N √(3 L / (2 N))` for `N > 0`.
private theorem sqrt_mul_eq {N L : ℝ} (hN : 0 < N) :
    √(3 * N * L / 2) = N * √(3 * L / (2 * N)) := by
  rw [show 3 * N * L / 2 = N ^ 2 * (3 * L / (2 * N)) by field_simp,
    sqrt_mul (sq_nonneg N), sqrt_sq hN.le]

-- In a round whose window sees no change of the means, an arm played at least once in the window
-- and without a large deviation has its index within `2 √(3 log n / (2 N))` above its mean.
private theorem index_bounds [Fintype α] [DecidableEq ι] {q : Fin n → α → ℝ} {r : α → ι → ℝ} {τ : ℕ}
    {A : ℕ → (Fin n → α) → ι} {ω : Fin n → α} {t : ℕ}
    (hclean : ∀ s ∈ Ico (t - τ) t, mean q r s = mean q r t) (k : ι)
    (hN : 1 ≤ windowCount τ (fun s => A s ω) t k)
    (hE : ¬ (1 ≤ windowCount τ (fun s => A s ω) t k ∧
      √(3 * windowCount τ (fun s => A s ω) t k * log n / 2) ≤ |deviation τ q r A ω t k|)) :
    mean q r t k < windowSum τ r (fun s => A s ω) ω t k / windowCount τ (fun s => A s ω) t k +
        √(3 * log n / (2 * windowCount τ (fun s => A s ω) t k)) ∧
      windowSum τ r (fun s => A s ω) ω t k / windowCount τ (fun s => A s ω) t k +
        √(3 * log n / (2 * windowCount τ (fun s => A s ω) t k)) <
      mean q r t k + 2 * √(3 * log n / (2 * windowCount τ (fun s => A s ω) t k)) := by
  set N := windowCount τ (fun s => A s ω) t k with hNdef
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hD : |deviation τ q r A ω t k| < N * √(3 * log n / (2 * N)) := by
    rw [← sqrt_mul_eq hN0]
    push Not at hE
    exact hE hN
  have hS : windowSum τ r (fun s => A s ω) ω t k = deviation τ q r A ω t k + N * mean q r t k := by
    unfold windowSum deviation
    rw [sum_sub_distrib, hNdef, windowCount]
    have : ∑ s ∈ (Ico (t - τ) t).filter (fun s => A s ω = k), mean q r s k =
        ∑ s ∈ (Ico (t - τ) t).filter (fun s => A s ω = k), mean q r t k :=
      sum_congr rfl fun s hs => by rw [hclean s (mem_filter.1 hs).1]
    rw [this, sum_const, nsmul_eq_mul]
    ring
  rw [hS, add_div, mul_div_cancel_left₀ _ hN0.ne']
  have h1 : -(√(3 * log n / (2 * N))) < deviation τ q r A ω t k / N := by
    rw [lt_div_iff₀ hN0]; nlinarith [neg_abs_le (deviation τ q r A ω t k)]
  have h2 : deviation τ q r A ω t k / N < √(3 * log n / (2 * N)) := by
    rw [div_lt_iff₀ hN0]; nlinarith [le_abs_self (deviation τ q r A ω t k)]
  constructor <;> linarith

-- The means are in `[0, 1]`.
private theorem mean_mem [Fintype α] {q : Fin n → α → ℝ} (hq0 : ∀ t a, 0 ≤ q t a)
    (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ} (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1)
    (t : ℕ) (i : ι) : mean q r t i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mean
  split_ifs with ht
  · refine ⟨sum_nonneg fun a _ => mul_nonneg (hq0 _ a) (hr a i).1, ?_⟩
    calc ∑ a, q ⟨t, ht⟩ a * r a i ≤ ∑ a, q ⟨t, ht⟩ a :=
          sum_le_sum fun a _ => mul_le_of_le_one_right (hq0 _ a) (hr a i).2
      _ = 1 := hq1 _
  · exact ⟨le_rfl, zero_le_one⟩

-- An indicator of a union is at most the sum of the indicators.
private theorem ite_or_le (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∨ Q then (1 : ℝ) else 0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

-- The mean of a constant plus a sum over rounds.
private theorem sum_weight_mul_add [Fintype α] {q : Fin n → α → ℝ} (hq1 : ∀ t, ∑ a, q t a = 1)
    (K : ℝ) (f g : (Fin n → α) → ℕ → ℝ) (S : Finset ℕ) :
    ∑ ω, weight q ω * (K + ∑ t ∈ S, (f ω t + g ω t)) =
      K + ∑ t ∈ S, (∑ ω, weight q ω * f ω t + ∑ ω, weight q ω * g ω t) := by
  simp only [mul_add, mul_sum]
  rw [sum_add_distrib, ← sum_mul, sum_weight hq1, one_mul, sum_comm]
  congr 1
  exact sum_congr rfl fun t _ => sum_add_distrib

/-- **For $n \ge 2$ rounds, a window length $\tau \ge 1$, rewards in $[0, 1]$ and $\Delta > 0$, a
sliding-window UCB policy plays an arm in rounds where it is worse than the best arm by at least
$\Delta$ at most $(n/\tau + 1)(6 \log n / \Delta^2 + 1) + \Upsilon \tau + 2$ times on average, with
$\Upsilon$ the number of changes of the mean rewards.** Let $\alpha$ be a finite set of states,
$\iota$ a finite nonempty set of arms, $r : \alpha \to \iota \to [0, 1]$ the rewards and $n \ge 2$.
The states of the rounds are independent, the state of round $s$ with law $q_s$; $m_s(i)$ is the
mean reward of arm $i$ in round $s$, $\Upsilon$ the number of rounds $1 \le u < n$ with
$m_u \ne m_{u-1}$ and $g_t(i) = \max_j m_t(j) - m_t(i)$ the gap of arm $i$ in round $t$. Let $A$ be
a sliding-window UCB policy with window length $\tau \ge 1$: its arm in round $t$ depends only on
the earlier rounds and has the largest index $S_t(i)/N_t(i) + \sqrt{3 \log n / (2 N_t(i))}$
($+\infty$ when $N_t(i) = 0$). Then for every arm $i$ and every $\Delta > 0$, the expected number of
rounds $t < n$ with $A_t = i$ and $g_t(i) \ge \Delta$ is at most
$$\Big(\frac{n}{\tau} + 1\Big)\Big(\frac{6 \log n}{\Delta^2} + 1\Big) + \Upsilon \tau + 2,$$
with $\log$ the natural logarithm.

Source: the counting lemma for windows and bounds of this form are from A. Garivier and E. Moulines,
*On upper-confidence bound policies for switching bandit problems*, Algorithmic Learning Theory (ALT
2011), Lecture Notes in Computer Science 6925, Springer, 2011, in substance. Derived here: the
constants. -/
theorem badPlays_le [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : Fin n → α → ℝ}
    (hq0 : ∀ t a, 0 ≤ q t a)
    (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ} (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1)
    {τ : ℕ} (hτ : 1 ≤ τ) (hn : 2 ≤ n) {A : ℕ → (Fin n → α) → ι} (hA : IsSlidingWindowUCB τ r A)
    (i : ι) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∑ ω, weight q ω * ((range n).filter fun t => A t ω = i ∧ Δ ≤ gap q r t i).card ≤
      (n / τ + 1) * (6 * log n / Δ ^ 2 + 1) + changes q r * τ + 2 := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < log n := log_pos (by linarith)
  set ℓ := 6 * log n / Δ ^ 2 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hstar : ∀ t, ∃ j, ∀ j', mean q r t j' ≤ mean q r t j := fun t => by
    obtain ⟨j, -, hj⟩ := exists_max_image univ (mean q r t) univ_nonempty
    exact ⟨j, fun j' => hj j' (mem_univ j')⟩
  choose js hjs using hstar
  have hmax : ∀ t, maxMean q r t = mean q r t (js t) := fun t =>
    le_antisymm (sup'_le _ _ fun j _ => hjs t j) (le_sup' _ (mem_univ _))
  -- every bad play has a small count, a change in its window, or a large deviation
  have hpt : ∀ ω, ((range n).filter fun t => A t ω = i ∧ Δ ≤ gap q r t i).card ≤
      ((range n).filter fun t => A t ω = i ∧ (windowCount τ (fun s => A s ω) t i : ℝ) < ℓ).card +
      ((range n).filter fun t => ¬ ∀ s ∈ Ico (t - τ) t, mean q r s = mean q r t).card +
      ((range n).filter fun t =>
        (1 ≤ windowCount τ (fun s => A s ω) t i ∧
          √(3 * windowCount τ (fun s => A s ω) t i * log n / 2) ≤ |deviation τ q r A ω t i|) ∨
        (1 ≤ windowCount τ (fun s => A s ω) t (js t) ∧
          √(3 * windowCount τ (fun s => A s ω) t (js t) * log n / 2) ≤
            |deviation τ q r A ω t (js t)|)).card := by
    intro ω
    refine (card_le_card ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    intro t ht
    rw [mem_filter, mem_range] at ht
    obtain ⟨htn, hAi, hgap⟩ := ht
    simp only [mem_union, mem_filter, mem_range]
    by_cases h1 : (windowCount τ (fun s => A s ω) t i : ℝ) < ℓ
    · exact Or.inl (Or.inl ⟨htn, hAi, h1⟩)
    by_cases h2 : ∀ s ∈ Ico (t - τ) t, mean q r s = mean q r t
    swap
    · exact Or.inl (Or.inr ⟨htn, h2⟩)
    refine Or.inr ⟨htn, ?_⟩
    by_contra hno
    push Not at h1
    rw [not_or] at hno
    have hNpos : (0 : ℝ) < windowCount τ (fun s => A s ω) t i := hℓ0.trans_le h1
    have hN1 : 1 ≤ windowCount τ (fun s => A s ω) t i := by
      have : 0 < windowCount τ (fun s => A s ω) t i := by exact_mod_cast hNpos
      omega
    have hbi := index_bounds h2 i hN1 hno.1
    have hsq : 2 * √(3 * log n / (2 * windowCount τ (fun s => A s ω) t i)) ≤ Δ := by
      have h6 : 6 * log n ≤ Δ ^ 2 * windowCount τ (fun s => A s ω) t i := by
        rw [hℓ, div_le_iff₀ (by positivity)] at h1; linarith
      have : √(3 * log n / (2 * windowCount τ (fun s => A s ω) t i)) ≤ Δ / 2 := by
        rw [← sqrt_sq (by linarith : (0 : ℝ) ≤ Δ / 2)]
        apply sqrt_le_sqrt
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have hgap' : Δ ≤ mean q r t (js t) - mean q r t i := by rw [← hmax]; exact hgap
    have hopt := hA.optimistic t ω (js t)
    rw [hAi] at hopt
    have hidx_i : ucbIndex τ r (fun s => A s ω) ω t i =
        ((windowSum τ r (fun s => A s ω) ω t i / windowCount τ (fun s => A s ω) t i +
          √(3 * log n / (2 * windowCount τ (fun s => A s ω) t i)) : ℝ) : WithTop ℝ) := by
      rw [ucbIndex, ite_eq_right (by omega)]
    rw [hidx_i] at hopt
    by_cases hNj : windowCount τ (fun s => A s ω) t (js t) = 0
    · rw [ucbIndex, ite_eq_left hNj] at hopt
      exact absurd hopt (not_le.2 (WithTop.coe_lt_top _))
    · rw [ucbIndex, ite_eq_right hNj, WithTop.coe_le_coe] at hopt
      have hbj := index_bounds h2 (js t) (Nat.one_le_iff_ne_zero.2 hNj) hno.2
      linarith [hbi.2, hbj.1]
  -- the three parts in expectation
  have hsmall : ∀ ω, (((range n).filter fun t =>
      A t ω = i ∧ (windowCount τ (fun s => A s ω) t i : ℝ) < ℓ).card : ℝ) ≤
      (n / τ + 1) * (ℓ + 1) := fun ω => small_count_le (fun s => A s ω) hτ i hℓ0.le n
  have hunclean : (((range n).filter fun t =>
      ¬ ∀ s ∈ Ico (t - τ) t, mean q r s = mean q r t).card : ℝ) ≤ changes q r * τ := by
    have h : ((range n).filter fun t => ¬ ∀ s ∈ Ico (t - τ) t, mean q r s = mean q r t).card ≤
        changes q r * τ := by convert unclean_count_le q r τ
    exact_mod_cast h
  have hdev : ∀ ω, (((range n).filter fun t =>
      (1 ≤ windowCount τ (fun s => A s ω) t i ∧
        √(3 * windowCount τ (fun s => A s ω) t i * log n / 2) ≤ |deviation τ q r A ω t i|) ∨
      (1 ≤ windowCount τ (fun s => A s ω) t (js t) ∧
        √(3 * windowCount τ (fun s => A s ω) t (js t) * log n / 2) ≤
          |deviation τ q r A ω t (js t)|)).card : ℝ) ≤
      ∑ t ∈ range n, ((if 1 ≤ windowCount τ (fun s => A s ω) t i ∧
        √(3 * windowCount τ (fun s => A s ω) t i * log n / 2) ≤ |deviation τ q r A ω t i|
        then 1 else 0) + (if 1 ≤ windowCount τ (fun s => A s ω) t (js t) ∧
        √(3 * windowCount τ (fun s => A s ω) t (js t) * log n / 2) ≤
          |deviation τ q r A ω t (js t)| then 1 else 0)) := by
    intro ω
    rw [natCast_card_filter]
    exact sum_le_sum fun t _ => ite_or_le _ _
  have hthm1 := fun t k => deviation_prob_le hq0 hq1 hr hA.causal hn1 τ t k
  have hw1 := sum_weight hq1
  calc ∑ ω, weight q ω * (((range n).filter fun t => A t ω = i ∧ Δ ≤ gap q r t i).card : ℝ)
      ≤ ∑ ω, weight q ω * ((n / τ + 1) * (ℓ + 1) + changes q r * τ +
          ∑ t ∈ range n, ((if 1 ≤ windowCount τ (fun s => A s ω) t i ∧
            √(3 * windowCount τ (fun s => A s ω) t i * log n / 2) ≤ |deviation τ q r A ω t i|
            then 1 else 0) + (if 1 ≤ windowCount τ (fun s => A s ω) t (js t) ∧
            √(3 * windowCount τ (fun s => A s ω) t (js t) * log n / 2) ≤
              |deviation τ q r A ω t (js t)| then 1 else 0))) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg hq0 ω)
        have h := hpt ω
        have h' : (((range n).filter fun t => A t ω = i ∧ Δ ≤ gap q r t i).card : ℝ) ≤ _ :=
          Nat.cast_le.2 h
        push_cast at h'
        linarith [hsmall ω, hdev ω]
    _ = (n / τ + 1) * (ℓ + 1) + changes q r * τ +
          ∑ t ∈ range n, (∑ ω, weight q ω * (if 1 ≤ windowCount τ (fun s => A s ω) t i ∧
            √(3 * windowCount τ (fun s => A s ω) t i * log n / 2) ≤ |deviation τ q r A ω t i|
            then 1 else 0) + ∑ ω, weight q ω * (if 1 ≤ windowCount τ (fun s => A s ω) t (js t) ∧
            √(3 * windowCount τ (fun s => A s ω) t (js t) * log n / 2) ≤
              |deviation τ q r A ω t (js t)| then 1 else 0)) := by
        exact sum_weight_mul_add hq1 _ _ _ _
    _ ≤ (n / τ + 1) * (ℓ + 1) + changes q r * τ +
          ∑ t ∈ range n, (2 * min τ t / (n : ℝ) ^ 3 + 2 * min τ t / (n : ℝ) ^ 3) := by
        gcongr with t ht
        · exact hthm1 t i
        · exact hthm1 t (js t)
    _ ≤ (n / τ + 1) * (ℓ + 1) + changes q r * τ + 2 := by
        gcongr
        calc ∑ t ∈ range n, (2 * min τ t / (n : ℝ) ^ 3 + 2 * min τ t / (n : ℝ) ^ 3)
            ≤ ∑ t ∈ range n, (4 * (n : ℝ) / (n : ℝ) ^ 3) := by
              refine sum_le_sum fun t ht => ?_
              have hmin : ((min τ t : ℕ) : ℝ) ≤ n := by
                exact_mod_cast (min_le_right τ t).trans (mem_range.1 ht).le
              have h3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
              calc 2 * ((min τ t : ℕ) : ℝ) / (n : ℝ) ^ 3 + 2 * ((min τ t : ℕ) : ℝ) / (n : ℝ) ^ 3
                  = 4 * ((min τ t : ℕ) : ℝ) / (n : ℝ) ^ 3 := by ring
                _ ≤ 4 * (n : ℝ) / (n : ℝ) ^ 3 := by gcongr
          _ = (4 : ℝ) / n := by
              rw [sum_const, card_range, nsmul_eq_mul]; field_simp
          _ ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith

/-- **For $n \ge 2$ rounds, a window length $\tau \ge 1$, rewards in $[0, 1]$ and gaps that are each
$0$ or at least $\Delta > 0$, the expected dynamic regret of a sliding-window UCB policy is at most
$K ((n/\tau + 1)(6 \log n / \Delta^2 + 1) + \Upsilon \tau + 2)$, with $K$ the number of arms and
$\Upsilon$ the number of changes of the mean rewards.** Let $\alpha$ be a finite set of states,
$\iota$ a finite nonempty set of $K$ arms, $r : \alpha \to \iota \to [0, 1]$ the rewards and
$n \ge 2$. The states of the rounds are independent, the state of round $s$ with law $q_s$; $m_s(i)$
is the mean reward of arm $i$ in round $s$, $\Upsilon$ the number of rounds $1 \le u < n$ with
$m_u \ne m_{u-1}$ and $g_t(i) = \max_j m_t(j) - m_t(i)$. Let $A$ be a sliding-window UCB policy with
window length $\tau \ge 1$, and $\Delta > 0$ such that every gap $g_t(j)$, $t < n$, is $0$ or at
least $\Delta$. Then
$$\mathbb{E} \sum_{t < n} \Big(\max_j m_t(j) - m_t(A_t)\Big) \le
K \Big(\Big(\frac{n}{\tau} + 1\Big)\Big(\frac{6 \log n}{\Delta^2} + 1\Big) + \Upsilon \tau +
2\Big),$$ with $\log$ the natural logarithm.

Source: bounds of this form are from A. Garivier and E. Moulines, *On upper-confidence bound
policies for switching bandit problems*, Algorithmic Learning Theory (ALT 2011), Lecture Notes in
Computer Science 6925, Springer, 2011, in substance. Derived here: the constants. -/
theorem dynamicRegret_le [Fintype α] [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : Fin n → α → ℝ}
    (hq0 : ∀ t a, 0 ≤ q t a)
    (hq1 : ∀ t, ∑ a, q t a = 1) {r : α → ι → ℝ} (hr : ∀ a i, r a i ∈ Set.Icc (0 : ℝ) 1)
    {τ : ℕ} (hτ : 1 ≤ τ) (hn : 2 ≤ n) {A : ℕ → (Fin n → α) → ι} (hA : IsSlidingWindowUCB τ r A)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ t < n, ∀ j, gap q r t j = 0 ∨ Δ ≤ gap q r t j) :
    ∑ ω, weight q ω * ∑ t ∈ range n, gap q r t (A t ω) ≤
      Fintype.card ι * ((n / τ + 1) * (6 * log n / Δ ^ 2 + 1) + changes q r * τ + 2) := by
  have hgap1 : ∀ t j, gap q r t j ≤ 1 := by
    intro t j
    have hm : maxMean q r t ≤ 1 := sup'_le _ _ fun k _ => (mean_mem hq0 hq1 hr t k).2
    have := (mean_mem hq0 hq1 hr t j).1
    unfold gap; linarith
  have hpt : ∀ ω, ∑ t ∈ range n, gap q r t (A t ω) ≤
      ∑ i, (((range n).filter fun t => A t ω = i ∧ Δ ≤ gap q r t i).card : ℝ) := by
    intro ω
    simp only [natCast_card_filter]
    rw [sum_comm]
    refine sum_le_sum fun t ht => ?_
    simp only [ite_and]
    rw [sum_ite_eq]
    simp only [mem_univ, ite_true]
    rcases hgap t (mem_range.1 ht) (A t ω) with h | h
    · rw [h]; positivity
    · rw [ite_eq_left h]; exact hgap1 t _
  calc ∑ ω, weight q ω * ∑ t ∈ range n, gap q r t (A t ω)
      ≤ ∑ ω, weight q ω *
          ∑ i, (((range n).filter fun t => A t ω = i ∧ Δ ≤ gap q r t i).card : ℝ) :=
        sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (weight_nonneg hq0 ω)
    _ = ∑ i, ∑ ω, weight q ω *
          (((range n).filter fun t => A t ω = i ∧ Δ ≤ gap q r t i).card : ℝ) := by
        simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ _i : ι, ((n / τ + 1) * (6 * log n / Δ ^ 2 + 1) + changes q r * τ + 2) :=
        sum_le_sum fun i _ => badPlays_le hq0 hq1 hr hτ hn hA i hΔ
    _ = Fintype.card ι * ((n / τ + 1) * (6 * log n / Δ ^ 2 + 1) + changes q r * τ + 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

end Cslib.MachineLearning.Bandit.SlidingWindowUCB
