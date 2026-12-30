/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SwitchingCostPolicyRegret
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Policy regret against losses with memory: play in blocks

The loss of a round may depend on the actions of the earlier rounds. The fair comparison is then
with one action played in every round, with the losses that this play itself causes: policy
regret. What can a learner guarantee when the losses remember only the last $m$ actions, and
what when they remember everything?

Actions form a finite nonempty set $A$ with $K$ elements. In round $t < T$ the loss
$L_t(h, i)$ of an action $i$ depends on the history $h = (h_0, \dots, h_{t-1})$ of the earlier
actions. With $\bar\imath$ a history whose actions are all $i$, the policy regret of a path $y$
is $\sum_t L_t(y_0, \dots, y_{t-1}; y_t) - \min_i \sum_t L_t(\bar\imath, i)$, and its external
regret is $\sum_t L_t(y_0, \dots, y_{t-1}; y_t) - \min_i \sum_t L_t(y_0, \dots, y_{t-1}; i)$.
For $T = NB$, round $t = jB + r$ with $j < N$ and $r < B$ is round $r$ of block $j$.

* `HasMemory`: the losses have memory $m$: $L_t(h, i)$ depends on $h$ only through its last
  $\min(m, t)$ actions.
* `blockPath`: for $x \in A^N$, the path that plays $x_j$ in every round of block $j$.
* `blockCost`: $c_j(i)$, the mean of $L_{jB+r}(\bar\imath, i)$ over $m \le r < B$, which is $0$
  when $m \ge B$.
* `firstActionLoss`: for an action $a$, the loss that is $0$ in round $0$ and from round $1$ on is
  $0$ if the first action was $a$ and $1$ otherwise.
* `block_policy_regret`: for losses in $[0, 1]$ with memory $m$ and every $x \in A^N$:
  $0 \le c_j(i) \le 1$; the block path incurs in rounds $m, \dots, B - 1$ of block $j$ losses
  that sum to $(B - m)c_j(x_j)$; and its policy regret is at most
  $Nm + (B - m)(\sum_j c_j(x_j) - \min_i \sum_j c_j(i))$, where $B - m$ is $0$ when $m \ge B$.
* `block_policy_regret_expected`: for losses in $[0, 1]$ with memory $m$ and a probability law of $x
  \in A^N$, with $R$ the expected regret of $x$ against the table $c$, the expected policy regret is
  at most $Nm + (B - m)R$; if $R \le C\sqrt N$ with $C \ge 0$, it is at most $Nm + (B - m)C\sqrt N$,
  at most $mT/B + C\sqrt{TB}$, and at most $(m + C)n^2$ when $N = n^2$ and $B = n$, so that $T =
  n^3$.
* `first_action_loss_regrets`: for $T \ge 1$, along every path the first-action loss of $a$ has
  policy regret $T - 1$ if the first action is not $a$ and $0$ if it is, and external regret $0$.
* `unlimited_memory_lower_bound`: for $T \ge 1$ and every probability law $q$ of the first action
  there is an action $a$ with $q(a) \le 1/K$ such that, for the first-action loss of $a$, every
  probability law of paths whose first action has law $q$ has expected policy regret
  $(T - 1)(1 - q(a)) \ge (1 - 1/K)(T - 1)$.

**Reading.** Let the losses lie in $[0, 1]$ and have memory $m$. In rounds $m, \dots, B - 1$ of
block $j$ the block path incurs losses that sum to $(B - m)c_j(x_j)$, and the table $c$ is defined
from the losses alone, without the path. The policy regret exceeds $B - m$ times the regret $\sum_j
c_j(x_j) - \min_i \sum_j c_j(i)$ of the block actions by at most $Nm$. With $B = n$ and $N = n^2$,
so that $T = n^3$, and $C \ge 0$, an expected regret at most $Cn$ on the blocks gives an expected
policy regret at most $(m + C)n^2$. For the lower bound, $q$ stands for the law of the first action
of a learner, which is chosen before any loss is seen. For the first-action loss of an action $a$
with $q(a) \le 1/K$, every law of paths whose first action has law $q$ has expected policy regret at
least $(1 - 1/K)(T - 1)$, which is $0$ for $K = 1$ or $T = 1$ and at least $(T - 1)/2$ for $K \ge
2$, while the external regret of every path is $0$.

Not claimed: a lower bound for losses with memory $m$, or a bound for a learner that changes its
action inside a block.

## References

* R. Arora, O. Dekel and A. Tewari, *Online bandit learning against an adaptive adversary: from
  regret to policy regret*, Proceedings of the 29th International Conference on Machine Learning
  (ICML), 2012.
* A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*, in N. Nisan, T.
  Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University
  Press, 2007, Chapter 4, Section 4.6.
* A. R. Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017, authors'
  version of December 13, 2016, §18.5.4, pp. 327–328, (18.19)–(18.20).
* N. Merhav, E. Ordentlich, G. Seroussi and M. J. Weinberger, *On sequential strategies for loss
  functions with memory*, IEEE Transactions on Information Theory 48(7), 2002.
-/

@[expose] public section

namespace MathlibExt.GameTheory.BlockPlayPolicyRegret

open Finset Convexity MathlibExt.GameTheory.Regret

variable {A : Type*}

/-- **Losses with memory $m$.** Let $A$ be a type of actions and $T$ a number of rounds, and for
each round $t < T$, each history $h = (h_0, \dots, h_{t-1})$ of $t$ earlier actions and each
action $i$, let $L_t(h, i)$ be a real loss. For a natural number $m$, the losses have memory $m$
when $L_t(h, i) = L_t(h', i)$ for every round $t$, every action $i$ and all histories $h, h'$ of
length $t$ with $h_s = h'_s$ for every $s < t$ with $t \le s + m$, that is, for the last
$\min(m, t)$ positions.

Source: losses that depend only on the last $m$ actions and on the action played are those of the
adversaries with bounded memory of R. Arora, O. Dekel and A. Tewari, *Online bandit learning against
an adaptive adversary: from regret to policy regret*, Proceedings of the 29th International
Conference on Machine Learning (ICML), 2012. Losses that depend on the history are those of A. R.
Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017, authors' version of
December 13, 2016, §18.5.4, pp. 327–328, (18.19)–(18.20). -/
def HasMemory {T : ℕ} (m : ℕ) (L : HistoryLoss T A) : Prop :=
  ∀ (t : Fin T) (h h' : Fin t.val → A), (∀ s : Fin t.val, t.val ≤ s.val + m → h s = h' s) →
    L t h = L t h'

/-- **Play in blocks.** For natural numbers $N$ and $B$, write a round $t < NB$ as $t = jB + r$
with $j < N$ and $r < B$: round $r$ of block $j$. For actions $x = (x_0, \dots, x_{N-1})$, the
block path plays $x_j$ in every round of block $j$.

Source: playing one action in each block of rounds is the block construction of R. Arora, O. Dekel
and A. Tewari, *Online bandit learning against an adaptive adversary: from regret to policy regret*,
Proceedings of the 29th International Conference on Machine Learning (ICML), 2012; blocks for losses
with memory go back to N. Merhav, E. Ordentlich, G. Seroussi and M. J. Weinberger, *On sequential
strategies for loss functions with memory*, IEEE Transactions on Information Theory 48(7), 2002. -/
def blockPath {N : ℕ} (B : ℕ) (x : Fin N → A) : Fin (N * B) → A :=
  fun t => x (finProdFinEquiv.symm t).1

/-- **Mean losses of the last rounds of a block.** Let $A$ be a type of actions and $N$, $B$, $m$
natural numbers, and for each round $t < NB$, each history $h$ of $t$ earlier actions and each
action $i$ let $L_t(h, i)$ be a real loss. Write round $jB + r$, with $j < N$ and $r < B$, as
round $r$ of block $j$. For a block $j$ and an action $i$, with $\bar\imath$ a history whose
actions are all $i$,
$$c_j(i) = \frac{1}{B - m}\sum_{m \le r < B} L_{jB+r}(\bar\imath, i)$$
where $B - m$ is the difference of natural numbers, $0$ when $m \ge B$, and a quotient by $0$ is
$0$. For $m < B$ it is the mean loss of rounds $m, \dots, B - 1$ of block $j$ when $i$ is played
in every round, and for $m \ge B$ it is $0$.

Source: introduced here as notation, for the play in blocks of R. Arora, O. Dekel and A. Tewari,
*Online bandit learning against an adaptive adversary: from regret to policy regret*, Proceedings of
the 29th International Conference on Machine Learning (ICML), 2012. -/
noncomputable def blockCost {N : ℕ} (m B : ℕ) (L : HistoryLoss (N * B) A) (j : Fin N) (i : A) :
    ℝ :=
  (∑ r : Fin B, if m ≤ r.val then L (finProdFinEquiv (j, r)) (fun _ => i) i else 0) /
    ((B - m : ℕ) : ℝ)

/-- **The loss that remembers the first action.** For a type $A$ of actions, an action $a$ and a
number $T$ of rounds, the loss $L_0(h, i) = 0$ and, for $1 \le t < T$, $L_t(h, i) = 0$ if the
first action $h_0$ of the history is $a$ and $L_t(h, i) = 1$ otherwise, for every history $h$ of
length $t$ and every action $i$.

Source: the adversary of the lower bound against losses with unlimited memory of R. Arora, O. Dekel
and A. Tewari, *Online bandit learning against an adaptive adversary: from regret to policy regret*,
Proceedings of the 29th International Conference on Machine Learning (ICML), 2012. -/
def firstActionLoss [DecidableEq A] {T : ℕ} (a : A) : HistoryLoss T A :=
  fun t h _ => if h0 : 0 < t.val then (if h ⟨0, h0⟩ = a then 0 else 1) else 0

-- A sum over the rounds is a sum over the blocks and the rounds inside a block.
private theorem sum_rounds {N B : ℕ} (f : Fin (N * B) → ℝ) :
    ∑ t, f t = ∑ j : Fin N, ∑ r : Fin B, f (finProdFinEquiv (j, r)) := by
  rw [← Fintype.sum_prod_type', ← finProdFinEquiv.sum_comp]

-- The number of rounds `r < B` with `m ≤ r` is `B - m`.
private theorem sum_tail_one (m B : ℕ) :
    (∑ r : Fin B, if m ≤ r.val then (1 : ℝ) else 0) = ((B - m : ℕ) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if m ≤ r then (1 : ℝ) else 0), sum_boole]
  congr 1
  have : (range B).filter (fun r => m ≤ r) = Ico m B := by
    ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]

-- The number of rounds `r < B` with `r < m` is at most `m`.
private theorem sum_head_one_le (m B : ℕ) :
    (∑ r : Fin B, if m ≤ r.val then (0 : ℝ) else 1) ≤ m := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if m ≤ r then (0 : ℝ) else 1)]
  have h : ∀ r ∈ range B, (if m ≤ r then (0 : ℝ) else 1) = if r < m then 1 else 0 := by
    intro r _
    split_ifs <;> first | rfl | omega
  rw [sum_congr rfl h, sum_boole]
  exact_mod_cast (card_le_card fun r hr => by
    simp only [mem_filter, mem_range] at hr ⊢; exact hr.2).trans (card_range m).le

-- `B - m` times the block cost is the sum of the losses over the rounds `r ≥ m` of the block.
private theorem mul_blockCost {N m B : ℕ} (L : HistoryLoss (N * B) A) (j : Fin N) (i : A) :
    ((B - m : ℕ) : ℝ) * blockCost m B L j i =
      ∑ r : Fin B, if m ≤ r.val then L (finProdFinEquiv (j, r)) (fun _ => i) i else 0 := by
  rcases Nat.eq_zero_or_pos (B - m) with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    refine (sum_eq_zero fun r _ => ?_).symm
    rw [ite_eq_right_iff.2 fun hr => by omega]
  · rw [blockCost, mul_div_cancel₀ _ (by exact_mod_cast h.ne')]

-- In a round `r ≥ m` of block `j`, the last `m` actions of a block path are `x j`.
private theorem priorActions_blockPath {N m B : ℕ} (x : Fin N → A) (j : Fin N) (r : Fin B)
    (hr : m ≤ r.val) (s : Fin (finProdFinEquiv (j, r)).val)
    (hs : (finProdFinEquiv (j, r)).val ≤ s.val + m) :
    priorActions (blockPath B x) (finProdFinEquiv (j, r)) s = x j := by
  have hsv : s.val < r.val + B * j.val := by simpa using s.isLt
  have hsv' : r.val + B * j.val ≤ s.val + m := by simpa using hs
  simp only [priorActions, blockPath, finProdFinEquiv_symm_apply]
  congr 1
  ext
  simp only [Fin.coe_divNat]
  have hB : 0 < B := by have := r.isLt; omega
  have hrB := r.isLt
  exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)

-- The action of a block path in a round of block `j` is `x j`.
private theorem blockPath_apply {N B : ℕ} (x : Fin N → A) (j : Fin N) (r : Fin B) :
    blockPath B x (finProdFinEquiv (j, r)) = x j := by
  simp [blockPath]

-- The number of rounds `t < T` with `t > 0`, times `c`.
private theorem sum_pos_rounds {T : ℕ} (hT : 0 < T) (c : ℝ) :
    (∑ t : Fin T, if 0 < t.val then c else 0) = ((T - 1 : ℕ) : ℝ) * c := by
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  simp [Fin.sum_univ_succ]

-- The first-action loss on the history of a path.
private theorem firstActionLoss_prior [DecidableEq A] {T : ℕ} (hT : 0 < T) (a : A)
    (x : Fin T → A) (t : Fin T) (i : A) :
    firstActionLoss a t (priorActions x t) i =
      if 0 < t.val then (if x ⟨0, hT⟩ = a then 0 else 1) else 0 := rfl

-- The first-action loss on a constant history.
private theorem firstActionLoss_const [DecidableEq A] {T : ℕ} (a : A) (t : Fin T) (i : A) :
    firstActionLoss a t (fun _ => i) i = if 0 < t.val then (if i = a then 0 else 1) else 0 := rfl

variable [Fintype A] [Nonempty A]

/-- **For losses in $[0, 1]$ with memory $m$ and every choice of one action $x_j$ in each of $N$
blocks of $B$ rounds, the losses of rounds $m, \dots, B - 1$ of block $j$ sum to $B - m$ times
their mean $c_j(x_j)$ when $x_j$ is played throughout, and the policy regret is at most
$Nm + (B - m)(\sum_j c_j(x_j) - \min_i \sum_j c_j(i))$, with $B - m = 0$ when $m \ge B$.**
Let $A$ be a finite nonempty set of actions, $N$, $B$, $m$ natural numbers and $T = NB$. For
each round $t < T$, each history $h = (h_0, \dots, h_{t-1})$ of $t$ earlier actions and each
action $i$, let $L_t(h, i) \in [0, 1]$ be a loss that depends on $h$ only through the $h_s$ with
$t \le s + m$ (memory $m$). Round $t = jB + r$, with $j < N$ and $r < B$, is round $r$ of block
$j$; for $x = (x_0, \dots, x_{N-1}) \in A^N$, the block path $a^x$ plays $x_j$ in every round of
block $j$. With $\bar\imath$ a history whose actions are all $i$, $B - m$ the difference of
natural numbers ($0$ when $m \ge B$) and a quotient by $0$ is $0$, let
$$c_j(i) = \frac{1}{B - m}\sum_{m \le r < B} L_{jB+r}(\bar\imath, i),$$
and let
$\mathrm{PR}(a) = \sum_{t < T} L_t(a_0, \dots, a_{t-1}; a_t) - \min_{i \in A}\sum_{t < T}
L_t(\bar\imath, i)$ be the policy regret of a path $a$. Then:

1. $0 \le c_j(i) \le 1$ for every block $j$ and action $i$;
2. for every $x \in A^N$ and block $j$, with $a = a^x$,
   $\sum_{m \le r < B} L_{jB+r}(a_0, \dots, a_{jB+r-1}; x_j) = (B - m)c_j(x_j)$;
3. for every $x \in A^N$,
   $\mathrm{PR}(a^x) \le Nm + (B - m)\bigl(\sum_{j < N} c_j(x_j) - \min_{i \in A}\sum_{j < N}
   c_j(i)\bigr)$.

Source: bounding the policy regret against losses with memory $m$ by the regret of play in blocks is
the reduction of R. Arora, O. Dekel and A. Tewari, *Online bandit learning against an adaptive
adversary: from regret to policy regret*, Proceedings of the 29th International Conference on
Machine Learning (ICML), 2012, who define policy regret; along a path it is the quantity of A. R.
Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017, authors' version of
December 13, 2016, §18.5.4, pp. 327–328, (18.19)–(18.20). For $m = 0$ the losses do not depend on
the history, and item 3 is the inequality form, for one sequence of block actions, of the block
identity for expert advice of A. Blum and Y. Mansour, *Learning, Regret Minimization, and
Equilibria*, in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game
Theory*, Cambridge University Press, 2007, Chapter 4, Section 4.6. -/
theorem block_policy_regret {N m B : ℕ} {L : HistoryLoss (N * B) A}
    (hL : ∀ t h i, 0 ≤ L t h i ∧ L t h i ≤ 1) (hmem : HasMemory m L) :
    (∀ j i, 0 ≤ blockCost m B L j i ∧ blockCost m B L j i ≤ 1) ∧
      (∀ (x : Fin N → A) (j : Fin N),
        (∑ r : Fin B, if m ≤ r.val then
            L (finProdFinEquiv (j, r)) (priorActions (blockPath B x) (finProdFinEquiv (j, r)))
              (x j)
          else 0) = ((B - m : ℕ) : ℝ) * blockCost m B L j (x j)) ∧
      ∀ x : Fin N → A, pathPolicyRegret L (blockPath B x) ≤
        N * m + ((B - m : ℕ) : ℝ) * ((∑ j, blockCost m B L j (x j)) -
          univ.inf' univ_nonempty (fun i => ∑ j, blockCost m B L j i)) := by
  have htail : ∀ (x : Fin N → A) (j : Fin N),
      (∑ r : Fin B, if m ≤ r.val then
          L (finProdFinEquiv (j, r)) (priorActions (blockPath B x) (finProdFinEquiv (j, r)))
            (x j)
        else 0) = ((B - m : ℕ) : ℝ) * blockCost m B L j (x j) := by
    intro x j
    rw [mul_blockCost]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · rw [hmem _ _ _ fun s hs => priorActions_blockPath x j r hr s hs]
    · rfl
  refine ⟨fun j i => ?_, htail, fun x => ?_⟩
  · have h0 : 0 ≤ ∑ r : Fin B,
        (if m ≤ r.val then L (finProdFinEquiv (j, r)) (fun _ => i) i else 0) :=
      sum_nonneg fun r _ => by split_ifs; exacts [(hL _ _ _).1, le_rfl]
    have h1 : (∑ r : Fin B,
        (if m ≤ r.val then L (finProdFinEquiv (j, r)) (fun _ => i) i else 0)) ≤
          ((B - m : ℕ) : ℝ) := by
      rw [← sum_tail_one]
      exact sum_le_sum fun r _ => by split_ifs; exacts [(hL _ _ _).2, le_rfl]
    exact ⟨div_nonneg h0 (Nat.cast_nonneg _), div_le_one_of_le₀ h1 (Nat.cast_nonneg _)⟩
  set M := univ.inf' univ_nonempty (fun i => ∑ j, blockCost m B L j i)
  have hj : ∀ j : Fin N, (∑ r : Fin B, L (finProdFinEquiv (j, r))
      (priorActions (blockPath B x) (finProdFinEquiv (j, r)))
        (blockPath B x (finProdFinEquiv (j, r)))) ≤
      m + ((B - m : ℕ) : ℝ) * blockCost m B L j (x j) := by
    intro j
    rw [← htail x j]
    calc _ ≤ ∑ r : Fin B, ((if m ≤ r.val then (0 : ℝ) else 1) +
          (if m ≤ r.val then L (finProdFinEquiv (j, r))
            (priorActions (blockPath B x) (finProdFinEquiv (j, r))) (x j) else 0)) := by
          refine sum_le_sum fun r _ => ?_
          rw [blockPath_apply]
          split_ifs
          · simp
          · simpa using (hL _ _ _).2
      _ ≤ _ := by
          rw [sum_add_distrib]
          exact add_le_add_left (sum_head_one_le m B) _
  have hreal : (∑ t, L t (priorActions (blockPath B x) t) (blockPath B x t)) ≤
      N * m + ((B - m : ℕ) : ℝ) * ∑ j, blockCost m B L j (x j) := by
    rw [sum_rounds]
    refine (sum_le_sum fun j _ => hj j).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  have hcomp : ((B - m : ℕ) : ℝ) * M ≤
      univ.inf' univ_nonempty (fun i => ∑ t, L t (fun _ => i) i) := by
    refine le_inf' _ _ fun i _ => ?_
    calc ((B - m : ℕ) : ℝ) * M ≤ ((B - m : ℕ) : ℝ) * ∑ j, blockCost m B L j i :=
          mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ i)) (Nat.cast_nonneg _)
      _ = ∑ j, ∑ r : Fin B,
          if m ≤ r.val then L (finProdFinEquiv (j, r)) (fun _ => i) i else 0 := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => mul_blockCost L j i
      _ ≤ ∑ t, L t (fun _ => i) i := by
          rw [sum_rounds]
          exact sum_le_sum fun j _ => sum_le_sum fun r _ => by
            split_ifs
            exacts [le_rfl, (hL _ _ _).1]
  rw [pathPolicyRegret, mul_sub]
  linarith

/-- **For losses in $[0, 1]$ with memory $m$ and every probability law of the actions of $N$
blocks of $B$ rounds, the expected policy regret is at most $Nm + (B - m)R$, where $R$ is the
expected regret of the block actions against the block means $c_j$; if $R \le C\sqrt N$ with
$C \ge 0$, it is at most $Nm + (B - m)C\sqrt N$ and at most $mT/B + C\sqrt{TB}$ for $T = NB$,
and at most $(m + C)n^2$ when $N = n^2$ and $B = n$.**
Let $A$ be a finite nonempty set of actions, $N$, $B$, $m$ natural numbers and $T = NB$. For
each round $t < T$, each history $h = (h_0, \dots, h_{t-1})$ of $t$ earlier actions and each
action $i$, let $L_t(h, i) \in [0, 1]$ be a loss that depends on $h$ only through the $h_s$ with
$t \le s + m$ (memory $m$). Round $t = jB + r$, with $j < N$ and $r < B$, is round $r$ of block
$j$; for $x = (x_0, \dots, x_{N-1}) \in A^N$, the block path $a^x$ plays $x_j$ in every round of
block $j$. With $\bar\imath$ a history whose actions are all $i$, $B - m$ the difference of
natural numbers ($0$ when $m \ge B$) and a quotient by $0$ is $0$, let
$$c_j(i) = \frac{1}{B - m}\sum_{m \le r < B} L_{jB+r}(\bar\imath, i),$$
and let
$\mathrm{PR}(a) = \sum_{t < T} L_t(a_0, \dots, a_{t-1}; a_t) - \min_{i \in A}\sum_{t < T}
L_t(\bar\imath, i)$ be the policy regret of a path $a$. Let $\mu$ be a probability law on $A^N$, let
$p_j(i) = \sum_{x : x_j = i}\mu(x)$,
$$R = \sum_{j < N}\sum_{i \in A} p_j(i)\,c_j(i) - \min_{i \in A}\sum_{j < N} c_j(i)$$
and $E = \sum_{x \in A^N}\mu(x)\,\mathrm{PR}(a^x)$. Then:

1. $E \le Nm + (B - m)R$;
2. for every real $C \ge 0$ with $R \le C\sqrt N$, $E \le Nm + (B - m)C\sqrt N$,
   $E \le mT/B + C\sqrt{TB}$, and $E \le (m + C)n^2$ for every natural number $n$ with
   $N = n^2$ and $B = n$.

Source: a policy regret of order $T^{2/3}$ against losses with memory $m$, by play in blocks with an
algorithm whose regret on $N$ rounds is of order $\sqrt N$, is in R. Arora, O. Dekel and A. Tewari,
*Online bandit learning against an adaptive adversary: from regret to policy regret*, Proceedings of
the 29th International Conference on Machine Learning (ICML), 2012. Derived here: the constants of
item 2, with their proofs. -/
theorem block_policy_regret_expected [DecidableEq A] {N m B : ℕ} {L : HistoryLoss (N * B) A}
    (hL : ∀ t h i, 0 ≤ L t h i ∧ L t h i ≤ 1) (hmem : HasMemory m L)
    (μ : StdSimplex ℝ (Fin N → A)) :
    let R := externalRegret (fun j i => ∑ x, μ.weights x * if x j = i then 1 else 0)
      (blockCost m B L)
    let E := ∑ x, μ.weights x * pathPolicyRegret L (blockPath B x)
    E ≤ N * m + ((B - m : ℕ) : ℝ) * R ∧
      ∀ C : ℝ, 0 ≤ C → R ≤ C * √N →
        E ≤ N * m + ((B - m : ℕ) : ℝ) * (C * √N) ∧
        E ≤ m * ((N * B : ℕ) : ℝ) / B + C * √(((N * B : ℕ) : ℝ) * B) ∧
        ∀ n : ℕ, N = n ^ 2 → B = n → E ≤ (m + C) * n ^ 2 := by
  intro R E
  have hpath := (block_policy_regret hL hmem).2.2
  have htot : ∑ x, μ.weights x = 1 := μ.total_of_fintype
  set M := univ.inf' univ_nonempty (fun i => ∑ j, blockCost m B L j i) with hM
  have hR : R = (∑ x, μ.weights x * ∑ j, blockCost m B L j (x j)) - M := by
    simp only [R, externalRegret, expectedLoss, cumulativeLoss]
    congr 1
    rw [show (∑ x, μ.weights x * ∑ j, blockCost m B L j (x j)) =
        ∑ j, ∑ x, μ.weights x * blockCost m B L j (x j) by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => mul_sum _ _ _]
    refine sum_congr rfl fun j _ => ?_
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp
  have hE : E ≤ N * m + ((B - m : ℕ) : ℝ) * R := by
    calc E ≤ ∑ x, μ.weights x * (N * m + ((B - m : ℕ) : ℝ) *
          ((∑ j, blockCost m B L j (x j)) - M)) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpath x) (μ.weights_nonneg x)
      _ = N * m + ((B - m : ℕ) : ℝ) * R := by
          have h : ∀ x, μ.weights x * (N * m + ((B - m : ℕ) : ℝ) *
              ((∑ j, blockCost m B L j (x j)) - M)) =
              (N * m : ℝ) * μ.weights x +
                ((B - m : ℕ) : ℝ) * (μ.weights x * ∑ j, blockCost m B L j (x j)) -
                  (((B - m : ℕ) : ℝ) * M) * μ.weights x := fun x => by ring
          simp_rw [h]
          rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, htot, hR]
          ring
  refine ⟨hE, fun C hC hRC => ?_⟩
  have hsN : 0 ≤ C * √N := mul_nonneg hC (Real.sqrt_nonneg _)
  have h1 : E ≤ N * m + ((B - m : ℕ) : ℝ) * (C * √N) :=
    hE.trans (by gcongr)
  have hBm : ((B - m : ℕ) : ℝ) ≤ B := by exact_mod_cast Nat.sub_le B m
  refine ⟨h1, ?_, fun n hN hB => ?_⟩
  · rcases Nat.eq_zero_or_pos B with hB0 | hB0
    · subst hB0
      have : IsEmpty (Fin (N * 0)) := by rw [Nat.mul_zero]; exact Fin.isEmpty'
      have hE0 : E = 0 := by
        simp only [E, pathPolicyRegret, univ_eq_empty, sum_empty, inf'_const, sub_self,
          mul_zero, sum_const_zero]
      simp [hE0]
    · have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
      have e1 : (m : ℝ) * ((N * B : ℕ) : ℝ) / B = N * m := by
        push_cast
        field_simp
      have e2 : √(((N * B : ℕ) : ℝ) * B) = B * √N := by
        push_cast
        rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self hBr.le, mul_comm]
      rw [e1, e2]
      refine h1.trans (add_le_add_right ?_ _)
      calc ((B - m : ℕ) : ℝ) * (C * √N) ≤ B * (C * √N) :=
            mul_le_mul_of_nonneg_right hBm hsN
        _ = C * (B * √N) := by ring
  · rw [hN, hB] at h1
    have hs : √(((n ^ 2 : ℕ) : ℝ)) = n := by
      push_cast
      exact Real.sqrt_sq (Nat.cast_nonneg _)
    rw [hs] at h1
    have hnm : ((n - m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n m
    have hCn : 0 ≤ C * n := mul_nonneg hC (Nat.cast_nonneg _)
    push_cast at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hnm hCn]

variable [DecidableEq A]

/-- **For $T \ge 1$ rounds and an action $a$, the loss that is $0$ in round $0$ and from the second
round on is $0$ if the first action was $a$ and $1$ otherwise has, along every path, policy regret
$0$ if the first action is $a$ and $T - 1$ otherwise, and external regret $0$.** Let $A$ be a finite
nonempty set of actions, $T \ge 1$ and $a \in A$. Let $L_0(h, i) = 0$ and, for $1 \le t < T$,
$L_t(h, i) = 0$ if $h_0 = a$ and $L_t(h, i) = 1$ otherwise, for every history $h = (h_0, \dots,
h_{t-1})$ and every action $i$. For a path $x = (x_0, \dots, x_{T-1}) \in A^T$, with $\bar\imath$ a
history whose actions are all $i$, the policy regret of $x$ is $\sum_{t < T} L_t(x_0, \dots,
x_{t-1}; x_t) - \min_{i \in A}\sum_{t < T} L_t(\bar\imath, i)$ and its external regret is $\sum_{t <
T} L_t(x_0, \dots, x_{t-1}; x_t) - \min_{i \in A}\sum_{t < T} L_t(x_0, \dots, x_{t-1}; i)$. Then:

1. the policy regret of $x$ is $0$ if $x_0 = a$ and $T - 1$ otherwise;
2. the external regret of $x$ is $0$.

Source: in substance, item 1 is a step of the lower bound against losses with unlimited memory of R.
Arora, O. Dekel and A. Tewari, *Online bandit learning against an adaptive adversary: from regret to
policy regret*, Proceedings of the 29th International Conference on Machine Learning (ICML), 2012,
whose adversary is this loss. External and policy regret along a path are the quantities of A. R.
Karlin and Y. Peres, *Game Theory, Alive*, American Mathematical Society, 2017, authors' version of
December 13, 2016, §18.5.4, pp. 327–328, (18.19)–(18.20). Derived here: item 2, with its proof. -/
theorem first_action_loss_regrets {T : ℕ} (hT : 0 < T) (a : A) (x : Fin T → A) :
    pathPolicyRegret (firstActionLoss a) x =
        ((T - 1 : ℕ) : ℝ) * (if x ⟨0, hT⟩ = a then 0 else 1) ∧
      pathExternalRegret (firstActionLoss a) x = 0 := by
  have hinf : univ.inf' univ_nonempty
      (fun i => ∑ t, firstActionLoss (T := T) a t (fun _ => i) i) = 0 := by
    simp_rw [firstActionLoss_const, sum_pos_rounds hT]
    refine le_antisymm ((inf'_le _ (mem_univ a)).trans (by simp)) (le_inf' _ _ fun i _ => ?_)
    split_ifs <;> simp
  constructor
  · rw [pathPolicyRegret, hinf, sub_zero]
    simp_rw [firstActionLoss_prior hT]
    rw [sum_pos_rounds hT]
  · have hc : (cumulativeLoss fun t => firstActionLoss a t (priorActions x t)) =
        fun _ => ∑ t : Fin T, if 0 < t.val then (if x ⟨0, hT⟩ = a then 0 else 1) else 0 :=
      funext fun i => by simp only [cumulativeLoss, firstActionLoss_prior hT]
    simp only [pathExternalRegret, externalRegret, expectedLoss, hc, inf'_const,
      firstActionLoss_prior hT, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      sub_self]

/-- **For $T \ge 1$ rounds, a finite set of $K$ actions and every probability law $q$ of the first
action, there is an action $a$ with $q(a) \le 1/K$ such that, for the loss that is $0$ in round $0$
and from the second round on is $0$ if the first action was $a$ and $1$ otherwise, every probability
law of paths whose first action has law $q$ has expected policy regret $(T - 1)(1 - q(a))$, which is
at least $(1 - 1/K)(T - 1)$.** Let $A$ be a finite nonempty set of $K$ actions, $T \ge 1$ and $q$ a
probability law on $A$. For $a \in A$ let $L^a_0(h, i) = 0$ and, for $1 \le t < T$, $L^a_t(h, i) =
0$ if $h_0 = a$ and $L^a_t(h, i) = 1$ otherwise, for every history $h = (h_0, \dots, h_{t-1})$ and
every action $i$. With $\bar\imath$ a history whose actions are all $i$, let $\mathrm{PR}_a(x) =
\sum_{t < T} L^a_t(x_0, \dots, x_{t-1}; x_t) - \min_{i \in A} \sum_{t < T} L^a_t(\bar\imath, i)$ be
the policy regret of a path $x \in A^T$. Then there is $a \in A$ with $q(a) \le 1/K$ such that every
probability law $\mu$ on $A^T$ with $\sum_{x : x_0 = b}\mu(x) = q(b)$ for every $b \in A$ satisfies

1. $\sum_{x \in A^T}\mu(x)\,\mathrm{PR}_a(x) = (T - 1)(1 - q(a))$;
2. $(1 - 1/K)(T - 1) \le \sum_{x \in A^T}\mu(x)\,\mathrm{PR}_a(x)$.

Source: in substance, the lower bound of order $T$ against losses with unlimited memory of R. Arora,
O. Dekel and A. Tewari, *Online bandit learning against an adaptive adversary: from regret to policy
regret*, Proceedings of the 29th International Conference on Machine Learning (ICML), 2012, with the
same loss. Derived here: this form, for every probability law of paths with a given law of the first
action, with its proof. -/
theorem unlimited_memory_lower_bound {T : ℕ} (hT : 0 < T) (q : StdSimplex ℝ A) :
    ∃ a, q.weights a ≤ 1 / Fintype.card A ∧
      ∀ μ : StdSimplex ℝ (Fin T → A),
        (∀ b, ∑ x, μ.weights x * (if x ⟨0, hT⟩ = b then 1 else 0) = q.weights b) →
        (∑ x, μ.weights x * pathPolicyRegret (firstActionLoss a) x) =
            ((T - 1 : ℕ) : ℝ) * (1 - q.weights a) ∧
          (1 - 1 / (Fintype.card A : ℝ)) * ((T - 1 : ℕ) : ℝ) ≤
            ∑ x, μ.weights x * pathPolicyRegret (firstActionLoss a) x := by
  have hK : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  obtain ⟨a, -, ha⟩ := exists_le_of_sum_le (f := q.weights)
    (g := fun _ => 1 / (Fintype.card A : ℝ)) univ_nonempty (by
      rw [q.total_of_fintype, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      rfl)
  refine ⟨a, ha, fun μ hμ => ?_⟩
  have htot : ∑ x, μ.weights x = 1 := μ.total_of_fintype
  have hexp : (∑ x, μ.weights x * pathPolicyRegret (firstActionLoss a) x) =
      ((T - 1 : ℕ) : ℝ) * (1 - q.weights a) := by
    simp_rw [(first_action_loss_regrets hT a _).1]
    have h : ∀ x : Fin T → A, μ.weights x * (((T - 1 : ℕ) : ℝ) *
        (if x ⟨0, hT⟩ = a then 0 else 1)) = ((T - 1 : ℕ) : ℝ) * (μ.weights x -
          μ.weights x * (if x ⟨0, hT⟩ = a then 1 else 0)) := fun x => by
      split_ifs <;> ring
    simp_rw [h]
    rw [← mul_sum, sum_sub_distrib, htot, hμ a]
  refine ⟨hexp, ?_⟩
  rw [hexp, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end MathlibExt.GameTheory.BlockPlayPolicyRegret
