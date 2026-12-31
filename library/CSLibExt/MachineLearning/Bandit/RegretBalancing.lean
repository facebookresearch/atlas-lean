/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.KnownModels
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Count

/-!
# Choosing between learning algorithms by balancing their regret bounds

Several learning algorithms run side by side, one step at a time. Learner `i` claims that after `n`
of its own steps its regret is at most `√(d_i n)`, but only some claims are true. The master plays,
at each round, an active learner with the least claimed bound `√(d_i n_i)`, and after each round
compares the active learners that have been played at least once: it removes every such learner `i`
whose claimed upper bound `(S_i + √(d_i n_i)) / n_i` on the common benchmark `m` is below the lower
bound `(S_j - √(c n_j)) / n_j` of another one `j` (`Fails`, `active`, `IsRun`), where `n_i` is the
number of plays of `i` and `S_i` their total reward (`count`, `cumReward`). The statements are
deterministic: they hold on every sequence of rewards on which the total reward of every learner is
at most `m n + √(c n)` after `n` plays and the claim of one learner `⋆` is true, `S_⋆(n) ≥ m n -
√(d_⋆ n)`, for the numbers of plays that occur. Square roots of negative numbers are `0`.

* `star_mem_active`: the learner with a true claim is never removed, whether the rule is followed or
  not.
* `balance_and_regret`: when the rule is followed, all the `d_i` are positive, the rewards are
  nonnegative and `m ≤ 1`, every learner `i` has `n_i ≤ 1 + (d_⋆ / d_i) n_⋆` at every time `t ≤ T`,
  and after `T` rounds `m T` minus the total reward is at most `√(d_⋆ T) + ∑_{i ≠ ⋆} (1 + (1 + d_⋆ /
  d_i) √(d_⋆ T) + (d_⋆ / d_i) √(c T))`. When all the `d_i` are equal, this is `√(d_⋆ T) + (M - 1)
  (1 + 2 √(d_⋆ T) + √(c T))` for `M` learners.

Once it has been played, the learner with a true claim has an upper bound at least `m`, and every
lower bound is at most `m`. A learner `i ≠ ⋆` played at least twice was active at its last play, so
it passed the test against `⋆` just after the previous round, at the counts of that play; the rule
at that play gives `d_i n_i ≤ d_⋆ n_⋆`, and the last play itself costs at most one.

## References

* A. Pacchiano, C. Dann, C. Gentile and P. Bartlett, *Regret Bound Balancing and Elimination for
  Model Selection in Bandits and RL*, 2020 (not read; unverified)
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.Bandit.RegretBalancing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The run -/

/-- **Number of plays of a learner before a round.** Let $i_t$ be the learner played at round $t =
0, 1, \dots$. For a learner $i$ and $t \in \mathbb{N}$, $n_i(t)$ is the number of rounds $s < t$
with $i_s = i$.

Source: notation for `KnownModels.plays`. -/
abbrev count (I : ℕ → ι) (i : ι) (t : ℕ) : ℕ := KnownModels.plays I t i

/-- **Total reward of the first plays of a learner.** Let $\rho_i(k)$ be the real reward of the
$(k+1)$-th play of learner $i$. The total reward of the first $n$ plays of $i$ is $S_i(n) = \sum_{k
< n} \rho_i(k)$, which is $0$ for $n = 0$.

Source: introduced here as notation. -/
noncomputable def cumReward (ρ : ι → ℕ → ℝ) (i : ι) (n : ℕ) : ℝ := ∑ k ∈ range n, ρ i k

/-- **The elimination test of regret bound balancing.** Let $\iota$ be a finite set of learners,
$d_i$ (for $i \in \iota$) and $c$ real numbers, $\rho_i(k)$ the real reward of the $(k+1)$-th play
of learner $i$, and $i_t \in \iota$ the learner played at round $t = 0, 1, \dots$; let $n_i(t)$ be
the number of rounds $s < t$ with $i_s = i$ and $S_i(n) = \sum_{k < n} \rho_i(k)$, with $\sqrt x =
0$ for $x < 0$. Then learner $i$ fails the test against $j$ at time $t$ when $n_i(t) \ge 1$, $n_j(t)
\ge 1$ and $$\frac{S_i(n_i(t)) + \sqrt{d_i n_i(t)}}{n_i(t)} < \frac{S_j(n_j(t)) - \sqrt{c\,
n_j(t)}}{n_j(t)}.$$ That is, the claimed upper bound of $i$ on the common reward benchmark is below
the lower bound of $j$.

Source: adapted from the elimination test of A. Pacchiano, C. Dann, C. Gentile and P. Bartlett,
*Regret Bound Balancing and Elimination for Model Selection in Bandits and RL*, 2020 (not read;
unverified), here with claimed bounds $\sqrt{d_i n}$ and a deviation term $\sqrt{c n}$ only on the
lower-bound side. -/
def Fails (d : ι → ℝ) (c : ℝ) (ρ : ι → ℕ → ℝ) (I : ℕ → ι) (t : ℕ) (i j : ι) : Prop :=
  1 ≤ count I i t ∧ 1 ≤ count I j t ∧
    (cumReward ρ i (count I i t) + √(d i * count I i t)) / count I i t <
      (cumReward ρ j (count I j t) - √(c * count I j t)) / count I j t

open Classical in
/-- **The active learners of regret bound balancing.** Let $\iota$ be a finite set of learners,
$d_i$ (for $i \in \iota$) and $c$ real numbers, $\rho_i(k)$ the real reward of the $(k+1)$-th play
of learner $i$, and $i_t \in \iota$ the learner played at round $t = 0, 1, \dots$; let $n_i(t)$ be
the number of rounds $s < t$ with $i_s = i$ and $S_i(n) = \sum_{k < n} \rho_i(k)$, with $\sqrt x =
0$ for $x < 0$. The active sets are $A_0 = \iota$ and $A_{t+1}$, the set of $i \in A_t$ for which no
$j \in A_t$ is such that $i$ fails the test against $j$ at time $t + 1$, where learner $i$ fails the
test against $j$ at time $t$ when $n_i(t) \ge 1$, $n_j(t) \ge 1$ and $$\frac{S_i(n_i(t)) + \sqrt{d_i
n_i(t)}}{n_i(t)} < \frac{S_j(n_j(t)) - \sqrt{c\, n_j(t)}}{n_j(t)}.$$

Source: adapted from the elimination test of A. Pacchiano, C. Dann, C. Gentile and P. Bartlett,
*Regret Bound Balancing and Elimination for Model Selection in Bandits and RL*, 2020 (not read;
unverified), here with claimed bounds $\sqrt{d_i n}$ and a deviation term $\sqrt{c n}$ only on the
lower-bound side. -/
noncomputable def active (d : ι → ℝ) (c : ℝ) (ρ : ι → ℕ → ℝ) (I : ℕ → ι) : ℕ → Finset ι
  | 0 => univ
  | t + 1 => (active d c ρ I t).filter fun i ↦ ¬ ∃ j ∈ active d c ρ I t, Fails d c ρ I (t + 1) i j

/-- **A run of regret bound balancing.** Let $\iota$ be a finite set of learners, $d_i$ (for $i \in
\iota$) and $c$ real numbers, $\rho_i(k)$ the real reward of the $(k+1)$-th play of learner $i$, and
$i_t \in \iota$ the learner played at round $t = 0, 1, \dots$; let $n_i(t)$ be the number of rounds
$s < t$ with $i_s = i$ and $S_i(n) = \sum_{k < n} \rho_i(k)$, with $\sqrt x = 0$ for $x < 0$. The
active sets are $A_0 = \iota$ and $A_{t+1}$, the set of $i \in A_t$ for which no $j \in A_t$ is such
that $i$ fails the test against $j$ at time $t + 1$, where learner $i$ fails the test against $j$ at
time $t$ when $n_i(t) \ge 1$, $n_j(t) \ge 1$ and $$\frac{S_i(n_i(t)) + \sqrt{d_i n_i(t)}}{n_i(t)} <
\frac{S_j(n_j(t)) - \sqrt{c\, n_j(t)}}{n_j(t)}.$$ The first $T$ rounds follow the rule of regret
bound balancing when, for every $t < T$, $i_t \in A_t$ and $\sqrt{d_{i_t} n_{i_t}(t)} \le \sqrt{d_j
n_j(t)}$ for every $j \in A_t$.

Source: the balancing rule of regret bound balancing and elimination, A. Pacchiano, C. Dann, C.
Gentile and P. Bartlett, *Regret Bound Balancing and Elimination for Model Selection in Bandits and
RL*, 2020 (not read; unverified), here with the claimed bounds $\sqrt{d_i n}$. -/
def IsRun (d : ι → ℝ) (c : ℝ) (ρ : ι → ℕ → ℝ) (I : ℕ → ι) (T : ℕ) : Prop :=
  ∀ t < T, I t ∈ active d c ρ I t ∧
    ∀ j ∈ active d c ρ I t, √(d (I t) * count I (I t) t) ≤ √(d j * count I j t)

/-! ### Elementary facts -/

omit [Fintype ι] in
private theorem count_zero (I : ℕ → ι) (i : ι) : count I i 0 = 0 := by
  simp [count, KnownModels.plays]

omit [Fintype ι] in
/-- **The count of a learner grows by one at the rounds where it is played.** Let $i_t$ be the
learner played at round $t = 0, 1, \dots$ and $n_i(t)$ the number of rounds $s < t$ with $i_s = i$.
Then $n_i(t + 1) = n_i(t) + 1$ if $i_t = i$, and $n_i(t + 1) = n_i(t)$ otherwise.

Source: derived here, from the recursion of the number of $s < t$ with a given property
(Nat.count_succ). -/
theorem count_succ (I : ℕ → ι) (i : ι) (t : ℕ) :
    count I i (t + 1) = count I i t + if I t = i then 1 else 0 := by
  simpa only [count, KnownModels.plays, Nat.count_eq_card_filter_range] using
    Nat.count_succ (fun s ↦ I s = i) t

omit [Fintype ι] in
private theorem count_le (I : ℕ → ι) (i : ι) (t : ℕ) : count I i t ≤ t := by
  simpa [count, KnownModels.plays] using card_filter_le (range t) (I · = i)

omit [Fintype ι] in
/-- **The count of a learner does not decrease.** Let $i_t$ be the learner played at round
$t = 0, 1, \dots$ and $n_i(t)$ the number of rounds $s < t$ with $i_s = i$. For $t \le u$,
$n_i(t) \le n_i(u)$.

Source: derived here, from the monotonicity of the number of $s < t$ with a given property
(Nat.count_monotone). -/
theorem count_mono (I : ℕ → ι) (i : ι) {t u : ℕ} (h : t ≤ u) :
    count I i t ≤ count I i u := by
  simpa only [count, KnownModels.plays, Nat.count_eq_card_filter_range] using
    Nat.count_monotone (fun s ↦ I s = i) h

omit [Fintype ι] [DecidableEq ι] in
private theorem cumReward_succ (ρ : ι → ℕ → ℝ) (i : ι) (n : ℕ) :
    cumReward ρ i (n + 1) = cumReward ρ i n + ρ i n := by
  simp [cumReward, sum_range_succ]

open Classical in
/-- **Membership in the active set of regret bound balancing after a round.** Let $\iota$ be a
finite set of learners, $d_i$ (for $i \in \iota$) and $c$ real numbers, $\rho_i(k)$ the real reward
of the $(k+1)$-th play of learner $i$, and $i_t \in \iota$ the learner played at round $t = 0, 1,
\dots$; let $n_i(t)$ be the number of rounds $s < t$ with $i_s = i$ and $S_i(n) = \sum_{k < n}
\rho_i(k)$, with $\sqrt x = 0$ for $x < 0$. The active sets are $A_0 = \iota$ and $A_{t+1}$, the set
of $i \in A_t$ for which no $j \in A_t$ is such that $i$ fails the test against $j$ at time $t + 1$,
where learner $i$ fails the test against $j$ at time $t$ when $n_i(t) \ge 1$, $n_j(t) \ge 1$ and
$$\frac{S_i(n_i(t)) + \sqrt{d_i n_i(t)}}{n_i(t)} < \frac{S_j(n_j(t)) - \sqrt{c\, n_j(t)}}{n_j(t)}.$$
Then a learner $i$ is in $A_{t+1}$ if and only if $i \in A_t$ and there is no $j \in A_t$ against
which $i$ fails the test at time $t + 1$.

Source: derived here. -/
theorem mem_active_succ {d : ι → ℝ} {c : ℝ} {ρ : ι → ℕ → ℝ} {I : ℕ → ι} {t : ℕ}
    {i : ι} : i ∈ active d c ρ I (t + 1) ↔
      i ∈ active d c ρ I t ∧ ¬ ∃ j ∈ active d c ρ I t, Fails d c ρ I (t + 1) i j := by
  simp only [active, mem_filter]

-- The total reward and the number of rounds, learner by learner.
private theorem sum_rewards (ρ : ι → ℕ → ℝ) (I : ℕ → ι) (T : ℕ) :
    ∑ t ∈ range T, ρ (I t) (count I (I t) t) = ∑ i, cumReward ρ i (count I i T) ∧
      ∑ i, (count I i T : ℝ) = T := by
  induction T with
  | zero => simp [count_zero, cumReward]
  | succ T ih =>
    have hc : ∀ i, count I i (T + 1) = count I i T + if I T = i then 1 else 0 :=
      fun i ↦ count_succ I i T
    refine ⟨?_, ?_⟩
    · rw [sum_range_succ, ih.1]
      have : ∀ i, cumReward ρ i (count I i (T + 1)) =
          cumReward ρ i (count I i T) + if I T = i then ρ i (count I i T) else 0 := by
        intro i
        rw [hc i]
        split_ifs <;> simp [cumReward_succ]
      simp only [this, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    · simp only [hc, Nat.cast_add, sum_add_distrib, ih.2]
      push_cast
      simp

/-! ### The learner with a true claim is never removed -/

/-- **The learner with a true claim is never removed.** Let $\iota$ be a finite set of learners,
$d_i$ (for $i \in \iota$), $c$ and $m$ real numbers, with $\sqrt x = 0$ for $x < 0$, $\rho_i(k)$
the reward of the $(k+1)$-th play of learner $i$, and $i_t$ the learner played at round
$t = 0, 1, \dots$. Write $n_i(t)$ for the number of rounds $s < t$ with $i_s = i$ and
$S_i(n) = \sum_{k < n} \rho_i(k)$. Learner $i$ fails the test against $j$ at time $t$ if
$n_i(t) \ge 1$, $n_j(t) \ge 1$ and
$$\frac{S_i(n_i(t)) + \sqrt{d_i n_i(t)}}{n_i(t)} < \frac{S_j(n_j(t)) - \sqrt{c\, n_j(t)}}{n_j(t)}.$$
The active sets are $A_0 = \iota$ and $A_{t+1} = \{i \in A_t : i$ fails the test at time $t + 1$
against no $j \in A_t\}$. Let $T \ge 0$ and $\star \in \iota$, and assume
$S_i(n) \le m n + \sqrt{c n}$ for every $i$ and every $n \le n_i(T)$, and
$S_\star(n) \ge m n - \sqrt{d_\star n}$ for every $n \le n_\star(T)$. Then $\star \in A_t$ for every
$t \le T$.

Source: derived here. That the rule of regret bound balancing and elimination does not remove a
learner whose claim is true, for stochastic rewards and with high probability, and that its regret
is then bounded in terms of that claim, is shown by A. Pacchiano, C. Dann, C. Gentile and P.
Bartlett, *Regret Bound Balancing and Elimination for Model Selection in Bandits and RL*, 2020 (not
read; unverified). Derived here: this deterministic form and the proof. -/
theorem star_mem_active {d : ι → ℝ} {c m : ℝ} {ρ : ι → ℕ → ℝ} {I : ℕ → ι} {star : ι} {T : ℕ}
    (hW : ∀ i, ∀ n ≤ count I i T, cumReward ρ i n ≤ m * n + √(c * n))
    (hstar : ∀ n ≤ count I star T, m * n - √(d star * n) ≤ cumReward ρ star n) :
    ∀ t ≤ T, star ∈ active d c ρ I t := by
  intro t
  induction t with
  | zero => intro _; simp [active]
  | succ t ih =>
    intro ht
    refine mem_active_succ.2 ⟨ih (by omega), ?_⟩
    rintro ⟨j, -, h1, h2, hlt⟩
    -- The claimed upper bound of the learner with a true claim is at least `m`, and every lower
    -- bound is at most `m`.
    have hn1 : (0 : ℝ) < count I star (t + 1) := by exact_mod_cast h1
    have hn2 : (0 : ℝ) < count I j (t + 1) := by exact_mod_cast h2
    have up : m ≤ (cumReward ρ star (count I star (t + 1)) +
        √(d star * count I star (t + 1))) / count I star (t + 1) := by
      rw [le_div_iff₀ hn1]
      linarith [hstar (count I star (t + 1)) (count_mono I star ht)]
    have lo : (cumReward ρ j (count I j (t + 1)) - √(c * count I j (t + 1))) /
        count I j (t + 1) ≤ m := by
      rw [div_le_iff₀ hn2]
      linarith [hW j (count I j (t + 1)) (count_mono I j ht)]
    linarith

/-! ### Balance and regret -/

-- `√(c k) ≤ √(c T)` for `k ≤ T`, whatever the sign of `c`.
private theorem sqrt_mul_le_sqrt_mul (c : ℝ) {k T : ℝ} (hk : 0 ≤ k) (hkT : k ≤ T) :
    √(c * k) ≤ √(c * T) := by
  rcases le_or_gt 0 c with hc | hc
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkT hc)
  · rw [Real.sqrt_eq_zero'.2 (by nlinarith)]
    exact Real.sqrt_nonneg _

-- When learner `i` is played at round `t`, `d_i n_i(t) ≤ d_⋆ n_⋆(t)`.
private theorem played_le {d : ι → ℝ} {c : ℝ} {ρ : ι → ℕ → ℝ} {I : ℕ → ι} {T t : ℕ} {star : ι}
    (hd : ∀ i, 0 < d i) (hrun : IsRun d c ρ I T) (ht : t < T)
    (hmem : star ∈ active d c ρ I t) :
    d (I t) * count I (I t) t ≤ d star * count I star t := by
  have h := (hrun t ht).2 star hmem
  exact (Real.sqrt_le_sqrt_iff (by have := hd star; positivity)).1 h

-- The last play of a learner that has been played: a round `s < T` with `I s = i` after which
-- `i` is not played before `T`.
omit [Fintype ι] in
private theorem exists_last_play (I : ℕ → ι) (i : ι) {T : ℕ} (h : 1 ≤ count I i T) :
    ∃ s < T, I s = i ∧ count I i T = count I i s + 1 := by
  have hne : ((range T).filter (I · = i)).Nonempty := by
    rw [← card_pos]; simpa [count, KnownModels.plays] using h
  set s := ((range T).filter (I · = i)).max' hne
  have hs : s ∈ (range T).filter (I · = i) := max'_mem _ hne
  rw [mem_filter, mem_range] at hs
  refine ⟨s, hs.1, hs.2, ?_⟩
  rw [← show count I i (s + 1) = count I i s + 1 by simp only [count_succ, hs.2, ↓reduceIte]]
  simp only [count, KnownModels.plays]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hx, hxi⟩
    exact ⟨Nat.lt_succ_of_le (le_max' _ x (by simp [hx, hxi])), hxi⟩
  · rintro ⟨hx, hxi⟩
    exact ⟨by omega, hxi⟩

/-- **Balancing the claimed regret bounds balances the plays and keeps the regret small.** Let
$\iota$ be a finite set of learners, $d_i$ (for $i \in \iota$), $c$ and $m$ real numbers, with
$\sqrt x = 0$ for $x < 0$, $\rho_i(k)$ the reward of the $(k+1)$-th play of learner $i$, and $i_t$
the learner played at round $t = 0, 1, \dots$. Write $n_i(t)$ for the number of rounds $s < t$ with
$i_s = i$ and $S_i(n) = \sum_{k < n} \rho_i(k)$. Learner $i$ fails the test against $j$ at time $t$
if $n_i(t) \ge 1$, $n_j(t) \ge 1$ and
$$\frac{S_i(n_i(t)) + \sqrt{d_i n_i(t)}}{n_i(t)} < \frac{S_j(n_j(t)) - \sqrt{c\, n_j(t)}}{n_j(t)}.$$
The active sets are $A_0 = \iota$ and $A_{t+1} = \{i \in A_t : i$ fails the test at time $t + 1$
against no $j \in A_t\}$. Let $T \ge 0$ and $\star \in \iota$, and assume
$S_i(n) \le m n + \sqrt{c n}$ for every $i$ and every $n \le n_i(T)$, and
$S_\star(n) \ge m n - \sqrt{d_\star n}$ for every $n \le n_\star(T)$. Assume moreover $d_i > 0$ for
every $i$, $\rho_i(k) \ge 0$ for every $i$ and every $k < n_i(T)$, $m \le 1$, and that the first
$T$ rounds follow the rule: for every $t < T$, $i_t \in A_t$ and
$\sqrt{d_{i_t} n_{i_t}(t)} \le \sqrt{d_j n_j(t)}$ for every $j \in A_t$.

1. For every learner $i$ and every $t \le T$: $n_i(t) \le 1 + (d_\star / d_i)\, n_\star(t)$.
2. The regret $m T - \sum_{t < T} \rho_{i_t}(n_{i_t}(t))$ is at most
   $\sqrt{d_\star T} + \sum_{i \ne \star} e_i$, where
   $e_i = 1 + (1 + d_\star / d_i) \sqrt{d_\star T} + (d_\star / d_i) \sqrt{c T}$.

So, up to one play, a learner $i$ is played at most $d_\star / d_i$ times as often as the learner
with a true claim.

Source: derived here. That the rule of regret bound balancing and elimination balances the plays and
has a regret bounded in terms of a true claim, for stochastic rewards and with high probability, is
shown by A. Pacchiano, C. Dann, C. Gentile and P. Bartlett, *Regret Bound Balancing and Elimination
for Model Selection in Bandits and RL*, 2020 (not read; unverified). Derived here: this
deterministic form with explicit constants, and the proof. -/
theorem balance_and_regret {d : ι → ℝ} {c m : ℝ} {ρ : ι → ℕ → ℝ} {I : ℕ → ι} {star : ι}
    {T : ℕ} (hd : ∀ i, 0 < d i) (hρ : ∀ i, ∀ k < count I i T, 0 ≤ ρ i k) (hm : m ≤ 1)
    (hW : ∀ i, ∀ n ≤ count I i T, cumReward ρ i n ≤ m * n + √(c * n))
    (hstar : ∀ n ≤ count I star T, m * n - √(d star * n) ≤ cumReward ρ star n)
    (hrun : IsRun d c ρ I T) :
    (∀ i, ∀ t ≤ T, (count I i t : ℝ) ≤ 1 + d star / d i * count I star t) ∧
    m * T - ∑ t ∈ range T, ρ (I t) (count I (I t) t) ≤
      √(d star * T) + ∑ i ∈ univ.erase star,
        (1 + (1 + d star / d i) * √(d star * T) + d star / d i * √(c * T)) := by
  have hact := star_mem_active (d := d) (I := I) hW hstar
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  refine ⟨fun i t ↦ ?_, ?_⟩
  · -- The balance, by induction on the time.
    induction t with
    | zero => intro _; simp only [count_zero, Nat.cast_zero, mul_zero, add_zero]; norm_num
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      have hmono : (count I star t : ℝ) ≤ count I star (t + 1) := by
        exact_mod_cast count_mono I star (Nat.le_succ t)
      have hq : 0 ≤ d star / d i := div_nonneg (hd star).le (hd i).le
      rw [count_succ]
      split_ifs with hit
      · have hp := played_le hd hrun (by omega : t < T) (hact t (by omega))
        rw [hit] at hp
        have : (count I i t : ℝ) ≤ d star / d i * count I star t := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (hd i)]
          linarith
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hmono hq]
      · push_cast
        nlinarith [mul_le_mul_of_nonneg_left hmono hq]
  · -- The regret, learner by learner.
    obtain ⟨hsumr, hsumn⟩ := sum_rewards ρ I T
    have hreg : m * T - ∑ t ∈ range T, ρ (I t) (count I (I t) t) =
        ∑ i, (m * count I i T - cumReward ρ i (count I i T)) := by
      rw [hsumr, ← hsumn, mul_sum, ← sum_sub_distrib]
    rw [hreg, ← add_sum_erase _ _ (mem_univ star)]
    have hcT : ∀ i, (count I i T : ℝ) ≤ T := fun i ↦ by exact_mod_cast count_le I i T
    refine add_le_add ?_ (sum_le_sum fun i hi ↦ ?_)
    · -- The learner with a true claim.
      have := hstar (count I star T) le_rfl
      have hs : √(d star * count I star T) ≤ √(d star * T) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hcT star) (hd star).le)
      linarith
    · -- Another learner: its regret is at most one play plus what its last test allows.
      have hq : 0 ≤ d star / d i := div_nonneg (hd star).le (hd i).le
      have hB : 1 ≤ 1 + (1 + d star / d i) * √(d star * T) + d star / d i * √(c * T) := by
        have := Real.sqrt_nonneg (d star * T)
        have := Real.sqrt_nonneg (c * T)
        nlinarith
      rcases Nat.eq_zero_or_pos (count I i T) with h0 | hpos
      · rw [h0]; simp only [Nat.cast_zero, mul_zero, cumReward, range_zero, sum_empty, sub_zero]
        linarith
      obtain ⟨s, hsT, hIs, hcount⟩ := exists_last_play I i hpos
      set a := count I i s with ha
      have hlast : m * (count I i T : ℝ) - cumReward ρ i (count I i T) ≤
          m * (a + 1) - cumReward ρ i a := by
        rw [hcount, cumReward_succ]
        push_cast
        linarith [hρ i a (by omega)]
      refine hlast.trans ?_
      rcases Nat.eq_zero_or_pos a with ha0 | ha0
      · rw [ha0]; simp only [Nat.cast_zero, zero_add, mul_one, cumReward, range_zero, sum_empty,
          sub_zero]
        linarith
      -- The last play follows a test passed against the learner with a true claim.
      have hs1 : 1 ≤ s := le_trans ha0 (count_le I i s)
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hmem := (hrun (s' + 1) hsT).1
      rw [hIs] at hmem
      have hpass := (mem_active_succ.1 hmem).2
      set k := count I star (s' + 1) with hk
      have hp := played_le hd hrun hsT (hact (s' + 1) hsT.le)
      rw [hIs] at hp
      have ha' : (0 : ℝ) < a := by exact_mod_cast ha0
      have hk' : (0 : ℝ) < k := by
        by_contra hk0
        have : (k : ℝ) = 0 := le_antisymm (not_lt.1 hk0) (Nat.cast_nonneg k)
        rw [this, mul_zero] at hp
        nlinarith [hd i]
      have htest : (cumReward ρ star k - √(c * k)) / k ≤ (cumReward ρ i a + √(d i * a)) / a := by
        by_contra hlt
        exact hpass ⟨star, hact s' (by omega), ha0, by exact_mod_cast hk', not_le.1 hlt⟩
      have hkT : (k : ℝ) ≤ T := hcT star |>.trans' (by exact_mod_cast count_mono I star hsT.le)
      have hstark := hstar k (count_mono I star hsT.le)
      -- Cross-multiplied test.
      rw [div_le_div_iff₀ hk' ha'] at htest
      have hratio : (a : ℝ) / k ≤ d star / d i := by
        rw [div_le_div_iff₀ hk' (hd i)]; linarith
      have hsa : √(d i * a) ≤ √(d star * T) :=
        (Real.sqrt_le_sqrt hp).trans (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left hkT (hd star).le))
      have hsk : √(d star * k) ≤ √(d star * T) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkT (hd star).le)
      have hck : √(c * k) ≤ √(c * T) := sqrt_mul_le_sqrt_mul c hk'.le hkT
      have hprod : (a : ℝ) / k * (√(d star * k) + √(c * k)) ≤
          d star / d i * (√(d star * T) + √(c * T)) :=
        mul_le_mul hratio (add_le_add hsk hck) (by positivity) hq
      -- `S_i(a) ≥ m a - (a/k)(√(d_⋆ k) + √(c k)) - √(d_i a)`.
      have key : (a : ℝ) * (m * k - √(d star * k) - √(c * k)) ≤
          k * (cumReward ρ i a + √(d i * a)) := by
        nlinarith [htest, mul_le_mul_of_nonneg_left hstark ha'.le]
      have hSi : m * a - (a : ℝ) / k * (√(d star * k) + √(c * k)) - √(d i * a) ≤
          cumReward ρ i a := by
        have e : (a : ℝ) / k * (√(d star * k) + √(c * k)) =
            a * (√(d star * k) + √(c * k)) / k := by ring
        have h2 : m * a - √(d i * a) - cumReward ρ i a ≤ a * (√(d star * k) + √(c * k)) / k := by
          rw [le_div_iff₀ hk']
          nlinarith [key]
        linarith
      nlinarith [hSi, hprod, hsa]

end Cslib.MachineLearning.Bandit.RegretBalancing
