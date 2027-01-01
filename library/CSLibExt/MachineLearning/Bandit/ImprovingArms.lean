/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
import MathlibExt.Order.SequenceChord
public import Mathlib.Topology.UnitInterval
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Arms that improve with their plays

Several training runs (models, prompts, skills) can be continued, and each gets better when it is
continued. A budget of `T` steps of training is shared among them. Which plan earns the largest
total reward, and does it help to follow the run that looks best?

**Setting.** There are `k ≥ 1` arms. The `j`-th play of arm `i` (`j = 1, 2, …`) gives the reward
`μ_i(j)`, without noise, and `F_i(n) = μ_i(1) + ⋯ + μ_i(n)` (`total`) is the total reward of `n`
plays of arm `i`. The reward of a play depends only on the arm and on how many times it has been
played, so the order of the plays does not change the total: a plan of `T` plays is given by its
numbers of plays `n_i`, with `∑_i n_i = T`, and earns `∑_i F_i(n_i)`.

* `total_le_sup`: if the rewards of every arm never decrease with its plays, every plan of `T`
  plays earns at most `max_i F_i(T)`: a plan that plays one arm only is best.
* `followReward_stepArms`: the rule that plays each arm once and then always an arm whose last
  reward is largest (the least one among ties) can earn only a fraction `ε` of what one arm earns.
  For `0 ≤ ε ≤ 1`, arm `0` gives `ε` at every play and arm `1` gives `0` at its first play and `1`
  later; both have nondecreasing rewards in `[0, 1]`, and for `T ≥ 2` the rule earns `(T - 1) ε`
  while playing arm `1` only earns `T - 1`.
* `sup_total_le_sq_mul_sum`: if the rewards never decrease and moreover every sequence
  `μ_i(0), μ_i(1), …` is concave for some value `μ_i(0) ≥ 0`, then with `T = k m`,
  `max_i F_i(T) ≤ k² ∑_i F_i(m)`: playing the arms equally often earns at least a fraction `1/k²`
  of the best plan, and every plan of `T` plays earns at most `k² ∑_i F_i(m)`.
* `equal_linearArms`: the fraction `1/k²` cannot be replaced by a larger constant. With arm `0`
  giving `j` at its `j`-th play and the other arms `0`, the equal plan earns the fraction
  `(m + 1)/(k (k m + 1))` of the best plan for `m ≥ 1`, which tends to `1/k²`.

For arms that get worse when they are played, playing the arm with the largest next reward is
optimal: Proposition 2, p. 1567, of Heidari, Kearns and Roth (not read; unverified). Here the best
arm is not known in advance; the statements compare plans and do not give a learning rule with a
guarantee beyond the factor `k²`.

The proofs are short. For nondecreasing rewards, `F` is a convex sequence with `F(0) = 0`, so it
lies below its chord: `T F(n) ≤ n F(T)` for `n ≤ T` (`mul_le_mul_of_increments_monotoneOn`), and
`∑_i F_i(n_i) ≤ ∑_i (n_i/T) F_i(T) ≤ max_i F_i(T)`. For a concave sequence `μ`, the concave
sequence `μ - μ(0)` lies above its chord from `0` to `k j` (`mul_le_mul_of_increments_antitoneOn`),
so `μ(k j) ≤ k μ(j) - (k - 1) μ(0) ≤ k μ(j)`; with `μ(k (j - 1) + r) ≤ μ(k j)` for `1 ≤ r ≤ k` this
gives `F(k m) ≤ k² F(m)`.

## References

* H. Heidari, M. Kearns and A. Roth, *Tight Policy Regret Bounds for Improving and Decaying
  Bandits*, IJCAI 2016, pp. 1562–1569: Proposition 1 (p. 1564), Proposition 2 (p. 1567), Algorithm 2
  and the remark on p. 1569 (not read; unverified), for arms whose rewards improve or decay with
  their plays.
-/

@[expose] public section

open Finset Filter Topology
open Cslib.MachineLearning.Sequence.HiddenMarkov (argmaxFin)
open scoped unitInterval

namespace Cslib.MachineLearning.Bandit.ImprovingArms

variable {k : ℕ}

/-! ### Plans -/

/-- **Total reward of the first n plays of an arm.** For the rewards $r(1), r(2), \dots$ of the
successive plays of an arm, $F(n) = r(1) + \dots + r(n)$, with $F(0) = 0$.

Source: introduced here as notation. -/
def total (r : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, r (j + 1)

-- The convexity step: for a nondecreasing reward sequence and `n ≤ T`,
-- `T (r 1 + ⋯ + r n) ≤ n (r 1 + ⋯ + r T)`, by the chord inequality for convex sequences.
private theorem mul_total_le {r : ℕ → ℝ} (hr : MonotoneOn r (Set.Ici 1)) {n T : ℕ}
    (hnT : n ≤ T) : T * total r n ≤ n * total r T := by
  refine MathlibExt.Order.SequenceChord.mul_le_mul_of_increments_monotoneOn (by simp [total])
    (fun a _ b _ hab ↦ ?_) hnT
  simp only [total, sum_range_succ, add_sub_cancel_left]
  exact hr (by simp) (by simp) (by omega)

/-- **If the rewards of every arm never decrease with its plays, a plan that plays one arm only has
the largest total reward.** There are $k \ge 1$ arms, numbered $0, \dots, k - 1$. The $j$-th play of
arm $i$ ($j = 1, 2, \dots$) gives the reward $\mu_i(j)$, without noise, and
$F_i(n) = \mu_i(1) + \dots + \mu_i(n)$ is the total reward of $n$ plays of arm $i$. The order of the
plays does not change the total, so a plan of $T$ plays is given by its numbers of plays
$n_0, \dots, n_{k-1}$, with $n_0 + \dots + n_{k-1} = T$, and earns
$F_0(n_0) + \dots + F_{k-1}(n_{k-1})$. Assume that $\mu_i(1) \le \mu_i(2) \le \dots$ for every arm
$i$, and let $T \ge 0$. Then every plan of $T$ plays earns at most $\max_i F_i(T)$, the total of the
best plan that plays one arm only.

Source: H. Heidari, M. Kearns and A. Roth, *Tight Policy Regret Bounds for Improving and Decaying
Bandits*, IJCAI 2016, Proposition 1, p. 1564 (not read; unverified). -/
theorem total_le_sup [NeZero k] {μ : Fin k → ℕ → ℝ} (hμ : ∀ i, MonotoneOn (μ i) (Set.Ici 1))
    (T : ℕ) (n : Fin k → ℕ) (hn : ∑ i, n i = T) :
    ∑ i, total (μ i) (n i) ≤ univ.sup' univ_nonempty fun i ↦ total (μ i) T := by
  set M := univ.sup' univ_nonempty fun i ↦ total (μ i) T
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · -- No plays.
    have h0 : ∀ i, n i = 0 := fun i ↦ by
      have := single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (mem_univ i)
      rw [hn] at this; omega
    have hM : M = 0 := by simp [M, total]
    simp [h0, total, hM]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  -- Each arm earns at most the fraction `n_i / T` of what it earns in `T` plays.
  have hle : ∀ i, total (μ i) (n i) ≤ n i / T * M := by
    intro i
    have hni : n i ≤ T := hn ▸ single_le_sum (fun j _ ↦ Nat.zero_le (n j)) (mem_univ i)
    have h := mul_total_le (hμ i) hni
    have hM := le_sup' (fun j ↦ total (μ j) T) (mem_univ i)
    rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
    calc total (μ i) (n i) * T = T * total (μ i) (n i) := mul_comm _ _
      _ ≤ n i * total (μ i) T := h
      _ ≤ n i * M := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)
  calc ∑ i, total (μ i) (n i) ≤ ∑ i, (n i : ℝ) / T * M := sum_le_sum fun i _ ↦ hle i
    _ = (∑ i, (n i : ℝ)) / T * M := by rw [← sum_mul, ← sum_div]
    _ = M := by rw [← Nat.cast_sum, hn, div_self hTpos.ne', one_mul]

/-! ### Following the best last reward -/

/-- **Numbers of plays of the rule that follows the best last reward.** Let $k \ge 1$ arms be
numbered $0, \dots, k - 1$, the $j$-th play of arm $i$ ($j = 1, 2, \dots$) giving the reward
$\mu_i(j)$. In the rounds $t = 0, 1, \dots$ the rule plays arm $t$ when $t < k$, and otherwise the
least arm $i$ that maximizes its last reward $\mu_i(n_i(t))$, where $n_i(t)$ is the number of plays
of arm $i$ before round $t$. The numbers of plays are $n_i(0) = 0$ and $n_i(t + 1) = n_i(t) + 1$ for
the arm played in round $t$, $n_i(t + 1) = n_i(t)$ for the others.

Source: the rule of Algorithm 2 of H. Heidari, M. Kearns and A. Roth, *Tight Policy Regret Bounds
for Improving and Decaying Bandits*, IJCAI 2016 (not read; unverified), with ties going to the least
arm. -/
noncomputable def followCounts [NeZero k] (μ : Fin k → ℕ → ℝ) : ℕ → Fin k → ℕ
  | 0 => 0
  | t + 1 =>
    let n := followCounts μ t
    let a : Fin k := if h : t < k then ⟨t, h⟩ else argmaxFin fun i ↦ μ i (n i)
    Function.update n a (n a + 1)

/-- **Arm played by the rule that follows the best last reward.** Let $k \ge 1$ arms be numbered $0,
\dots, k - 1$, the $j$-th play of arm $i$ ($j = 1, 2, \dots$) giving the reward $\mu_i(j)$. In the
rounds $t = 0, 1, \dots$ the rule plays arm $t$ when $t < k$, and otherwise the least arm $i$ that
maximizes its last reward $\mu_i(n_i(t))$, where $n_i(t)$ is the number of plays of arm $i$ before
round $t$. It is the arm played in round $t$.

Source: the rule of Algorithm 2 of H. Heidari, M. Kearns and A. Roth, *Tight Policy Regret Bounds
for Improving and Decaying Bandits*, IJCAI 2016 (not read; unverified), with ties going to the least
arm. -/
noncomputable def followArm [NeZero k] (μ : Fin k → ℕ → ℝ) (t : ℕ) : Fin k :=
  if h : t < k then ⟨t, h⟩ else argmaxFin fun i ↦ μ i (followCounts μ t i)

/-- **Total reward of the rule that follows the best last reward.** Let $k \ge 1$ arms be numbered
$0, \dots, k - 1$, the $j$-th play of arm $i$ ($j = 1, 2, \dots$) giving the reward $\mu_i(j)$. In
the rounds $t = 0, 1, \dots$ the rule plays arm $t$ when $t < k$, and otherwise the least arm $i$
that maximizes its last reward $\mu_i(n_i(t))$, where $n_i(t)$ is the number of plays of arm $i$
before round $t$. With $a_t$ the arm played in round $t$, the total reward of the first $T$ rounds
is $\sum_{t < T} \mu_{a_t}(n_{a_t}(t) + 1)$.

Source: the rule of Algorithm 2 of H. Heidari, M. Kearns and A. Roth, *Tight Policy Regret Bounds
for Improving and Decaying Bandits*, IJCAI 2016 (not read; unverified), with ties going to the least
arm. -/
noncomputable def followReward [NeZero k] (μ : Fin k → ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, μ (followArm μ t) (followCounts μ t (followArm μ t) + 1)

-- The numbers of plays after one more round.
private theorem followCounts_succ [NeZero k] (μ : Fin k → ℕ → ℝ) (t : ℕ) :
    followCounts μ (t + 1) = Function.update (followCounts μ t) (followArm μ t)
      (followCounts μ t (followArm μ t) + 1) := rfl

-- Of two values, the first is chosen when it is at least the second.
private theorem argmaxFin_two {f : Fin 2 → ℝ} (h : f 1 ≤ f 0) : argmaxFin f = 0 := by
  have hl : List.finRange 2 = [0, 1] := rfl
  simp [argmaxFin, hl, List.argmax_cons, not_lt.2 h]

/-- **Two arms, one giving $\varepsilon$ at every play and one giving $0$ at its first play and $1$
later.** For $\varepsilon \in [0, 1]$, arm $0$ gives $\varepsilon$ at every play, and arm $1$ gives
$0$ at its first play and $1$ at every later play; at the index $0$, which is not a play, the values
are $\varepsilon$ and $0$.

Source: introduced here. -/
noncomputable def stepArms (ε : I) : Fin 2 → ℕ → ℝ :=
  ![fun _ ↦ (ε : ℝ), fun j ↦ if j ≤ 1 then 0 else 1]

-- The rule on the two arms: after `t ≥ 2` rounds, the first arm has `t - 1` plays and the second
-- one play.
private theorem followCounts_stepArms (ε : I) :
    ∀ t, followCounts (stepArms ε) (t + 2) = ![t + 1, 1] := by
  intro t
  induction t with
  | zero =>
    funext i
    fin_cases i <;> rfl
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by ring, followCounts_succ]
    have harm : followArm (stepArms ε) (t + 2) = 0 := by
      rw [followArm, dite_eq_right (by omega), ih]
      exact argmaxFin_two (by simp [stepArms, ε.2.1])
    rw [harm, ih]
    funext i
    fin_cases i <;> simp

/-- **On two arms with nondecreasing rewards in $[0, 1]$, following the best last reward earns only
a fraction $\varepsilon$ of what one arm earns.** There are $k \ge 1$ arms, numbered $0, \dots, k -
1$. The $j$-th play of arm $i$ ($j = 1, 2, \dots$) gives the reward $\mu_i(j)$, without noise, and
$F_i(n) = \mu_i(1) + \dots + \mu_i(n)$ is the total reward of $n$ plays of arm $i$. The order of the
plays does not change the total, so a plan of $T$ plays is given by its numbers of plays $n_0,
\dots, n_{k-1}$, with $n_0 + \dots + n_{k-1} = T$, and earns $F_0(n_0) + \dots + F_{k-1}(n_{k-1})$.
Consider the rule that plays each arm once, in the order $0, 1, \dots, k - 1$, and then always an
arm whose last reward is largest, the least one among ties. Let $0 \le \varepsilon \le 1$ and take
two arms: arm $0$ gives $\varepsilon$ at every play, and arm $1$ gives $0$ at its first play and $1$
at every later play.

1. Both arms have nondecreasing rewards, with values in $[0, 1]$.
2. For every $T \ge 2$, the rule earns $(T - 1)\varepsilon$ in $T$ plays, while the plan that plays
   arm $1$ only earns $T - 1$.

Source: the rule is Algorithm 2 of H. Heidari, M. Kearns and A. Roth, *Tight Policy Regret Bounds
for Improving and Decaying Bandits*, IJCAI 2016 (not read; unverified), with ties going to the least
arm, and the remark on p. 1569 of that work says that it fails for arms whose rewards increase (not
read; unverified). Derived here: the example and its numbers, with their proof. -/
theorem followReward_stepArms (ε : I) :
    (∀ i, MonotoneOn (stepArms ε i) (Set.Ici 1) ∧ ∀ j, 0 ≤ stepArms ε i j ∧ stepArms ε i j ≤ 1) ∧
    ∀ T, 2 ≤ T → followReward (stepArms ε) T = (T - 1) * ε ∧
      total (stepArms ε 1) T = T - 1 := by
  refine ⟨fun i ↦ ?_, fun T hT ↦ ?_⟩
  · fin_cases i
    · exact ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ ↦ ⟨ε.2.1, ε.2.2⟩⟩
    · refine ⟨fun a _ b _ hab ↦ ?_, fun j ↦ ?_⟩
      · simp only [stepArms, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        split_ifs <;> first | omega | norm_num
      · simp only [stepArms, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        split_ifs <;> norm_num
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le hT
  refine ⟨?_, ?_⟩
  · -- The first two rounds, then the first arm in every round.
    rw [followReward, sum_range_add]
    have hfirst : ∑ t ∈ range 2, stepArms ε (followArm (stepArms ε) t)
        (followCounts (stepArms ε) t (followArm (stepArms ε) t) + 1) = ε := by
      simp [sum_range_succ, followArm, followCounts, stepArms]
    have hrest : ∀ t, stepArms ε (followArm (stepArms ε) (2 + t))
        (followCounts (stepArms ε) (2 + t) (followArm (stepArms ε) (2 + t)) + 1) = ε := by
      intro t
      have ha : followArm (stepArms ε) (2 + t) = 0 := by
        rw [followArm, dite_eq_right (by omega), add_comm, followCounts_stepArms]
        exact argmaxFin_two (by simp [stepArms, ε.2.1])
      rw [ha]
      simp [stepArms]
    rw [hfirst, sum_congr rfl fun t _ ↦ hrest t, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  · rw [total, sum_range_add]
    have hrest : ∀ j ∈ range T, stepArms ε 1 (2 + j + 1) = 1 := fun j _ ↦ by
      simp [stepArms]
    rw [sum_congr rfl hrest]
    simp [stepArms, sum_range_succ]
    ring

/-! ### Playing all the arms equally -/

-- For a concave sequence with `μ(0) ≥ 0` and `c ≥ 1`, `μ(c j) ≤ c μ(j)`, by the chord inequality
-- for the concave sequence `μ - μ(0)` between `0` and `c j`.
private theorem le_mul_of_concave {r : ℕ → ℝ} (hconc : ∀ j, r j + r (j + 2) ≤ 2 * r (j + 1))
    (h0 : 0 ≤ r 0) {c : ℕ} (hc : 1 ≤ c) (j : ℕ) : r (c * j) ≤ c * r j := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [mul_zero]; nlinarith
  have hanti : Antitone fun k ↦ (fun x ↦ r x - r 0) (k + 1) - (fun x ↦ r x - r 0) k :=
    antitone_nat_of_succ_le fun k ↦ by have := hconc k; linarith
  have h := MathlibExt.Order.SequenceChord.mul_le_mul_of_increments_antitoneOn
    (π := fun x ↦ r x - r 0) (N := c * j) (by simp) (hanti.antitoneOn _)
    (Nat.le_mul_of_pos_left j hc)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  push_cast at h
  have : r (c * j) - r 0 ≤ c * (r j - r 0) := by
    rw [← mul_le_mul_iff_of_pos_left hjR]; nlinarith
  nlinarith

-- `F(k m) ≤ k² F(m)` for a nondecreasing sequence with `μ(k j) ≤ k μ(j)` for `j ≥ 1`.
private theorem total_mul_le {r : ℕ → ℝ} (hr : MonotoneOn r (Set.Ici 1)) (c : ℕ)
    (hc : ∀ j, 1 ≤ j → r (c * j) ≤ c * r j) : ∀ m, total r (c * m) ≤ c ^ 2 * total r m := by
  intro m
  induction m with
  | zero => simp [total]
  | succ m ih =>
    have e1 : total r (c * (m + 1)) = total r (c * m) + ∑ x ∈ range c, r (c * m + x + 1) := by
      rw [Nat.mul_succ, total, total, sum_range_add]
    have e2 : total r (m + 1) = total r m + r (m + 1) := by rw [total, total, sum_range_succ]
    rw [e1, e2]
    -- The `c` new plays each earn at most `r (c (m + 1)) ≤ c r (m + 1)`.
    have hblock : ∑ x ∈ range c, r (c * m + x + 1) ≤ c * (c * r (m + 1)) := by
      calc ∑ x ∈ range c, r (c * m + x + 1) ≤ ∑ _x ∈ range c, r (c * (m + 1)) :=
            sum_le_sum fun x hx ↦ hr (by simp) (by simp; nlinarith [mem_range.1 hx])
              (by have := mem_range.1 hx; rw [Nat.mul_succ]; omega)
        _ = c * r (c * (m + 1)) := by simp
        _ ≤ c * (c * r (m + 1)) :=
            mul_le_mul_of_nonneg_left (hc (m + 1) (by omega)) (Nat.cast_nonneg _)
    nlinarith

/-- **If the rewards do not decrease and are concave with a nonnegative value at 0, playing the k
arms equally often earns at least a fraction 1/k² of the best plan.** There are $k \ge 1$ arms,
numbered $0, \dots, k - 1$. The $j$-th play of arm $i$ ($j = 1, 2, \dots$) gives the reward
$\mu_i(j)$, without noise, and $F_i(n) = \mu_i(1) + \dots + \mu_i(n)$ is the total reward of $n$
plays of arm $i$. The order of the plays does not change the total, so a plan of $T$ plays is given
by its numbers of plays $n_0, \dots, n_{k-1}$, with $n_0 + \dots + n_{k-1} = T$, and earns
$F_0(n_0) + \dots + F_{k-1}(n_{k-1})$. Assume that, for every arm $i$, $\mu_i(1) \le \mu_i(2) \le
\dots$, and that a value $\mu_i(0) \ge 0$ is given such that $\mu_i(j) + \mu_i(j + 2) \le 2\mu_i(j +
1)$ for every $j \ge 0$: the sequence $\mu_i(0), \mu_i(1), \dots$ is concave. Let $m \ge 0$ and $T =
km$.

1. $\max_i F_i(T) \le k^2 \sum_i F_i(m)$: playing every arm $m$ times earns at least
   $\max_i F_i(T)/k^2$.
2. Every plan of $T$ plays earns at most $k^2 \sum_i F_i(m)$.

Source: derived here. Arms whose rewards improve or decay with their plays are the subject of H.
Heidari, M. Kearns and A. Roth, *Tight Policy Regret Bounds for Improving and Decaying Bandits*,
IJCAI 2016 (not read; unverified). -/
theorem sup_total_le_sq_mul_sum [NeZero k] {μ : Fin k → ℕ → ℝ}
    (hμ : ∀ i, MonotoneOn (μ i) (Set.Ici 1)) (h0 : ∀ i, 0 ≤ μ i 0)
    (hconc : ∀ i j, μ i j + μ i (j + 2) ≤ 2 * μ i (j + 1)) (m : ℕ) :
    (univ.sup' univ_nonempty fun i ↦ total (μ i) (k * m)) ≤ k ^ 2 * ∑ i, total (μ i) m ∧
    ∀ n : Fin k → ℕ, ∑ i, n i = k * m →
      ∑ i, total (μ i) (n i) ≤ k ^ 2 * ∑ i, total (μ i) m := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  -- The rewards are nonnegative: `μ(1) ≥ μ(0) ≥ 0` and they never decrease.
  have hnn : ∀ i j, 0 ≤ μ i (j + 1) := by
    intro i j
    have h12 := hμ i (show (1 : ℕ) ∈ Set.Ici 1 by simp) (show (2 : ℕ) ∈ Set.Ici 1 by simp)
      (by norm_num)
    have hc := hconc i 0
    have h1j := hμ i (show (1 : ℕ) ∈ Set.Ici 1 by simp) (show j + 1 ∈ Set.Ici 1 by simp)
      (by omega)
    simp only [zero_add] at hc
    linarith [h0 i]
  have htot0 : ∀ i n, 0 ≤ total (μ i) n := fun i n ↦ sum_nonneg fun j _ ↦ hnn i j
  -- `F_i(k m) ≤ k² F_i(m)` for every arm.
  have harm : ∀ i, total (μ i) (k * m) ≤ k ^ 2 * total (μ i) m := by
    intro i
    exact total_mul_le (hμ i) k (fun j _ ↦ le_mul_of_concave (hconc i) (h0 i)
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne k)) j) m
  have h1 : (univ.sup' univ_nonempty fun i ↦ total (μ i) (k * m)) ≤
      k ^ 2 * ∑ i, total (μ i) m := by
    refine sup'_le _ _ fun i _ ↦ (harm i).trans ?_
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ ↦ htot0 j m) (mem_univ i))
      (by positivity)
  exact ⟨h1, fun n hn ↦ (total_le_sup hμ (k * m) n hn).trans h1⟩

/-- **Arms on which equal plays earn a fraction of the best single-arm plan that tends to $1/k^2$.**
For $k \ge 1$ arms numbered $0, \dots, k - 1$, arm $0$ gives $j$ at its $j$-th play and the other
arms give $0$; at the index $0$, which is not a play, every arm has the value $0$.

Source: introduced here. -/
def linearArms [NeZero k] : Fin k → ℕ → ℝ := fun i j ↦ if i = 0 then j else 0

-- `1 + 2 + ⋯ + n = n (n + 1) / 2`.
private theorem total_id (n : ℕ) : total (fun j ↦ (j : ℝ)) n = n * (n + 1) / 2 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, sum_range_succ, ← total, ih]
    push_cast
    ring

/-- **The fraction 1/k² cannot be replaced by a larger constant.** There are $k \ge 1$ arms,
numbered $0, \dots, k - 1$. The $j$-th play of arm $i$ ($j = 1, 2, \dots$) gives the reward
$\mu_i(j)$, without noise, and $F_i(n) = \mu_i(1) + \dots + \mu_i(n)$ is the total reward of $n$
plays of arm $i$. The order of the plays does not change the total, so a plan of $T$ plays is given
by its numbers of plays $n_0, \dots, n_{k-1}$, with $n_0 + \dots + n_{k-1} = T$, and earns
$F_0(n_0) + \dots + F_{k-1}(n_{k-1})$. Let arm $0$ give $j$ at its $j$-th play and the other arms
give $0$, and let $\mu_i(0) = 0$ for every arm.

1. Every arm has nondecreasing rewards, and every sequence $\mu_i(0), \mu_i(1), \dots$ is concave.
2. For every $m \ge 1$, playing every arm $m$ times earns the fraction
   $\sum_i F_i(m) / \max_i F_i(km) = (m + 1)/(k(km + 1))$ of the plan that plays arm $0$ only $km$
   times.
3. This fraction tends to $1/k^2$ as $m \to \infty$.

Source: derived here. -/
theorem equal_linearArms [NeZero k] :
    (∀ i : Fin k, MonotoneOn (linearArms i) (Set.Ici 1) ∧ 0 ≤ linearArms i 0 ∧
      ∀ j, linearArms i j + linearArms i (j + 2) ≤ 2 * linearArms i (j + 1)) ∧
    (∀ m, 1 ≤ m → (∑ i, total ((linearArms : Fin k → ℕ → ℝ) i) m) /
      (univ.sup' univ_nonempty fun i ↦ total ((linearArms : Fin k → ℕ → ℝ) i) (k * m)) =
        (m + 1) / (k * (k * m + 1))) ∧
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) / (k * (k * m + 1))) atTop (𝓝 (1 / k ^ 2)) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have htot : ∀ (i : Fin k) n, total (linearArms i) n =
      if i = 0 then (n : ℝ) * (n + 1) / 2 else 0 := by
    intro i n
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ← total_id n]
      simp [linearArms, hi, total]
    · simp [linearArms, hi, total]
  refine ⟨fun i ↦ ⟨fun a _ b _ hab ↦ ?_, ?_, fun j ↦ ?_⟩, fun m hm ↦ ?_, ?_⟩
  · simp only [linearArms]; split_ifs <;> simp [hab]
  · simp only [linearArms]; split_ifs <;> simp
  · simp only [linearArms]; split_ifs <;> push_cast <;> linarith
  · simp only [htot, sum_ite_eq', mem_univ, ite_true]
    have hsup : (univ.sup' univ_nonempty fun i : Fin k ↦
        if i = 0 then ((k * m : ℕ) : ℝ) * ((k * m : ℕ) + 1) / 2 else 0) =
          ((k * m : ℕ) : ℝ) * ((k * m : ℕ) + 1) / 2 := by
      refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
      · split_ifs <;> [exact le_rfl; positivity]
      · exact le_sup'_of_le _ (mem_univ 0) (by simp)
    rw [hsup]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    push_cast
    field_simp
  · -- `(m + 1) / (k (k m + 1)) = 1 / k² + (k - 1) / (k² (k m + 1))`.
    have hlim : Tendsto (fun m : ℕ ↦ (k : ℝ) * m + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop hk)
    have h2 := (tendsto_inv_atTop_zero.comp hlim).const_mul (((k : ℝ) - 1) / k ^ 2)
    have h3 := (tendsto_const_nhds (x := 1 / (k : ℝ) ^ 2)).add h2
    rw [mul_zero, add_zero] at h3
    refine h3.congr fun m ↦ ?_
    have : (0 : ℝ) < k * m + 1 := by positivity
    simp only [Function.comp]
    field_simp
    ring

end Cslib.MachineLearning.Bandit.ImprovingArms
