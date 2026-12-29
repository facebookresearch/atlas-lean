/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BlockPlayPolicyRegret
import Mathlib.Tactic.NormNum

/-!
# Tests for policy regret against losses with memory

* Memory $0$: for losses $\ell_t(i) \in [0, 1]$ that do not depend on the history, the block
  cost is the block mean $\frac{1}{B}\sum_{r < B}\ell_{jB+r}(i)$, and the external regret of the
  block path is at most $B(\sum_j c_j(x_j) - \min_i \sum_j c_j(i))$.
* Blocks of $m + 1$ rounds: the block cost is the loss of the last round of the block under
  constant play, and the policy regret is at most $Nm + \sum_j c_j(x_j) - \min_i \sum_j c_j(i)$.
* One action: the policy regret of a block path is at most $Nm$, and the first-action loss has
  policy regret $0$ on every path.
* The delayed switching loss has memory $2$. With base losses $0$, two actions, $N = 2$ blocks of
  $B = 3$ rounds and the block actions (true, false), every block cost is $0$, the policy regret is
  $1$, and the bound of the block theorem gives at most $4$.
* One round: the first-action loss has expected policy regret $0$ under every law of paths.
* Two actions, three rounds and a first action of law $(1/2, 1/2)$: for the action that the lower
  bound chooses, the expected policy regret is $1$ under every law of paths with this law of the
  first action, and the external regret is $0$ on every path.

The first three tests use bounded losses of the indicated memory, with history independence built
into the first test. The one-action first-action test assumes $T \ge 1$. The last test assumes equal
first-action probabilities and considers path laws with that first-action marginal.
-/

open Finset Convexity MathlibExt.GameTheory.Regret MathlibExt.GameTheory.BlockPlayPolicyRegret

namespace MathlibExtTest.GameTheory.BlockPlayPolicyRegret

/-- **Memory $0$.** For a finite nonempty set $A$ of actions, natural numbers $N$ and $B$, losses
$\ell_t(i) \in [0, 1]$ for rounds $t < NB$ that do not depend on the history, and block actions
$x \in A^N$: the block cost of block $j$ for memory $0$ is
$c_j(i) = \frac{1}{B}\sum_{r < B}\ell_{jB+r}(i)$ (with a quotient by $0$ equal to $0$), and the
external regret of the block path is at most
$B\bigl(\sum_j c_j(x_j) - \min_i \sum_j c_j(i)\bigr)$. -/
example {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] {N B : ℕ}
    (ℓ : Fin (N * B) → A → ℝ) (hℓ : ∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) (x : Fin N → A) :
    (∀ j i, blockCost 0 B (fun t _ => ℓ t) j i =
      (∑ r : Fin B, ℓ (finProdFinEquiv (j, r)) i) / B) ∧
    pathExternalRegret (fun t _ => ℓ t) (blockPath B x) ≤
      B * ((∑ j, blockCost 0 B (fun t _ => ℓ t) j (x j)) -
        univ.inf' univ_nonempty (fun i => ∑ j, blockCost 0 B (fun t _ => ℓ t) j i)) := by
  refine ⟨fun j i => by simp [blockCost], ?_⟩
  have h := (block_policy_regret (L := fun t _ => ℓ t) (m := 0) (fun t _ i => hℓ t i)
    (fun _ _ _ _ => rfl)).2.2 x
  rw [pathPolicyRegret_oblivious] at h
  simpa using h

/-- **Blocks of $m + 1$ rounds.** For losses in $[0, 1]$ with memory $m$ on $N$ blocks of
$m + 1$ rounds, the block cost $c_j(i)$ is the loss of the last round $m$ of block $j$ when $i$
is played in every round, and the policy regret of the block path of $x$ is at most
$Nm + \sum_j c_j(x_j) - \min_i \sum_j c_j(i)$. -/
example {A : Type*} [Fintype A] [Nonempty A] {N m : ℕ} (L : HistoryLoss (N * (m + 1)) A)
    (hL : ∀ t h i, 0 ≤ L t h i ∧ L t h i ≤ 1) (hmem : HasMemory m L) (x : Fin N → A) :
    (∀ j i, blockCost m (m + 1) L j i = L (finProdFinEquiv (j, Fin.last m)) (fun _ => i) i) ∧
    pathPolicyRegret L (blockPath (m + 1) x) ≤ N * m + ((∑ j, blockCost m (m + 1) L j (x j)) -
      univ.inf' univ_nonempty (fun i => ∑ j, blockCost m (m + 1) L j i)) := by
  refine ⟨fun j i => ?_, ?_⟩
  · rw [blockCost, Fin.sum_univ_castSucc,
      sum_eq_zero fun r _ => ite_eq_right_iff.2 fun h => absurd h (by simp)]
    simp
  · simpa using (block_policy_regret hL hmem).2.2 x

/-- **One action, play in blocks.** With a single action, for losses in $[0, 1]$ with memory $m$
on $N$ blocks of $B$ rounds, the policy regret of the block path is at most $Nm$. -/
example {N m B : ℕ} (L : HistoryLoss (N * B) Unit) (hL : ∀ t h i, 0 ≤ L t h i ∧ L t h i ≤ 1)
    (hmem : HasMemory m L) (x : Fin N → Unit) :
    pathPolicyRegret L (blockPath B x) ≤ N * m := by
  simpa using (block_policy_regret hL hmem).2.2 x

/-- **One action, the first-action loss.** With a single action and $T \ge 1$ rounds, the loss
that from the second round on is $0$ if the first action was that action and $1$ otherwise has
policy regret $0$ along the path. -/
example {T : ℕ} (hT : 0 < T) (x : Fin T → Unit) :
    pathPolicyRegret (firstActionLoss ()) x = 0 := by
  simp [(first_action_loss_regrets hT () x).1]

/-- **The delayed switching loss has memory $2$.** For a type $A$ of actions, $T$ rounds and base
losses $\ell_t(i)$, the loss $\ell_t(i)$ plus $1$ when the history has length $t \ge 2$ and its
last two actions differ, plus $0$ otherwise, has memory $2$. -/
theorem switchingLoss_hasMemory_two {A : Type*} [DecidableEq A] {T : ℕ} (ℓ : Fin T → A → ℝ) :
    HasMemory 2 (switchingLoss ℓ) := by
  intro t h h' hh
  funext i
  unfold switchingLoss delayedSwitch
  by_cases h2 : 2 ≤ t.val
  · simp only [dite_eq_left_of_eq_true (eq_true h2)]
    rw [hh ⟨t.val - 1, by omega⟩ (by simp only; omega),
      hh ⟨t.val - 2, by omega⟩ (by simp only; omega)]
  · simp only [dite_eq_right_of_eq_false (eq_false h2)]

/-- **The delayed switching loss in two blocks of three rounds.** With two actions (true and
false), base losses $0$, $N = 2$ blocks of $B = 3$ rounds and memory $m = 2$: every block cost is
$0$; the block path of (true, false), which plays true, true, true, false, false, false, has
policy regret $1$; and the bound $Nm + (B - m)(\sum_j c_j(x_j) - \min_i \sum_j c_j(i))$ of the
block theorem gives at most $4$. -/
example :
    (∀ j i, blockCost 2 3 (switchingLoss (T := 2 * 3) fun _ (_ : Bool) => (0 : ℝ)) j i = 0) ∧
    pathPolicyRegret (switchingLoss fun _ _ => (0 : ℝ)) (blockPath 3 ![true, false]) = 1 ∧
    pathPolicyRegret (switchingLoss fun _ _ => (0 : ℝ)) (blockPath 3 ![true, false]) ≤ 4 := by
  have hc : ∀ j i, blockCost 2 3 (switchingLoss (T := 2 * 3) fun _ (_ : Bool) => (0 : ℝ)) j i
      = 0 := fun j i => by simp [blockCost, switchingLoss, delayedSwitch]
  refine ⟨hc, ?_, ?_⟩
  · rw [(switching_regret_path _ _).2]
    simp [pathExternalRegret, externalRegret, expectedLoss, cumulativeLoss, Fin.sum_univ_succ,
      delayedSwitch, priorActions, blockPath]
    rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]
    norm_num
  · have h := (block_policy_regret (fun t h i => ⟨?_, ?_⟩)
      (switchingLoss_hasMemory_two (T := 2 * 3) fun _ (_ : Bool) => (0 : ℝ))).2.2 ![true, false]
    · simp only [hc, sum_const_zero, inf'_const, sub_self, mul_zero, add_zero] at h
      norm_num at h
      exact h
    · simp only [switchingLoss, delayedSwitch, zero_add]; split_ifs <;> norm_num
    · simp only [switchingLoss, delayedSwitch, zero_add]; split_ifs <;> norm_num

/-- **One round.** For a finite nonempty set of actions, an action $a$ and $T = 1$ round, the
first-action loss of $a$, which is $0$ in round $0$, has expected policy regret $0$ under every
probability law of paths. -/
example {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] (a : A)
    (μ : StdSimplex ℝ (Fin 1 → A)) :
    ∑ x, μ.weights x * pathPolicyRegret (firstActionLoss a) x = 0 := by
  simp [(first_action_loss_regrets one_pos a _).1]

/-- **Two actions, three rounds, a first action of law $(1/2, 1/2)$.** For a law $q$ on the two
actions with $q(\mathrm{true}) = q(\mathrm{false})$, there is an action $a$ such that, for the loss
that is $0$ in round $0$ and from the second round on is $0$ if the first action was $a$ and $1$
otherwise, every probability law of paths of three rounds whose first action has law $q$ has
expected policy regret $1$, and every path has external regret $0$. -/
example (q : StdSimplex ℝ Bool) (hq : q.weights true = q.weights false) :
    ∃ a, ∀ μ : StdSimplex ℝ (Fin 3 → Bool),
      (∀ b, ∑ x, μ.weights x * (if x 0 = b then 1 else 0) = q.weights b) →
      ∑ x, μ.weights x * pathPolicyRegret (firstActionLoss a) x = 1 ∧
        ∀ x : Fin 3 → Bool, pathExternalRegret (firstActionLoss a) x = 0 := by
  obtain ⟨a, -, h⟩ := unlimited_memory_lower_bound (T := 3) (by norm_num) q
  have htot := q.total_of_fintype
  rw [Fintype.sum_bool] at htot
  have hq2 : q.weights a = 1 / 2 := by cases a <;> linarith
  refine ⟨a, fun μ hμ => ⟨?_, fun x => (first_action_loss_regrets (by norm_num) a x).2⟩⟩
  rw [(h μ hμ).1, hq2]
  norm_num

end MathlibExtTest.GameTheory.BlockPlayPolicyRegret
