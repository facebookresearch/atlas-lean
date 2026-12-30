/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BalancedTreeExploration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for exploring a tree so that every policy can be judged

* Two levels: one state at level $0$, three at level $1$; the action `true` leads to two states
  and the action `false` to one. For $h = 1$ the balanced policy plays `true` with probability
  $2/3$ and `false` with probability $1/3$. For the policy that always plays `true`, the sum of
  the ratios is $6 = |X_1||A|$ against the balanced policy and $8$ against the uniform policy.
* One play of the balanced policy in the same tree, with the weights $1/2, 1/2, 1$ of the
  environment at level $1$ and the loss $1$: the estimate has mean $1$ and second moment $3$,
  below the bound $6$.
* One action: for a policy that gives it the weight $1$, the sum of the ratios is at most $|X_h|$.
* Level $h = 0$: the balanced policy is uniform at level $0$, and the sum of the ratios is
  $|X_0||A|$ for every nonnegative policy that sums to one.
* Three actions and $h = 2$ on the path
  where only one action leads on: the second moments are $27$ under the uniform policy and $3$ under
  the balanced policy.

In the tests for one action and for $h = 0$ the levels, the parents and the policy are hypotheses;
every other hypothesis of the theorems is proved.
-/

open Finset MathlibExt.GameTheory.BalancedTreeExploration

namespace MathlibExtTest.GameTheory.BalancedTreeExploration

-- The levels of the two-level example: one state at level `0`, three at level `1`.
private abbrev L (k : ℕ) : Type := Fin (2 * k + 1)

-- The parents: the states `0` and `1` of each level `k + 1` come from the action `true` at the
-- state `0` of level `k`, the other states from the action `false`.
private def P (k : ℕ) (y : L (k + 1)) : L k × Bool := (⟨0, by omega⟩, decide (y.val < 2))

-- The policy that always plays `true`.
private noncomputable def alwaysTrue (k : ℕ) (_ : L k) (a : Bool) : ℝ := if a then 1 else 0

-- The uniform policy on two actions.
private noncomputable def unif (k : ℕ) (_ : L k) (_ : Bool) : ℝ := 1 / 2

-- The counts of the root and of its actions for the level `1`.
private theorem counts :
    count P 1 0 (0 : L 0) = 3 ∧ countAction P 0 0 (0 : L 0) true = 2 ∧
      countAction P 0 0 (0 : L 0) false = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- **Two levels.** In the tree with one state at level $0$ and three states at level $1$, of
which two come from the action `true` and one from the action `false`, the balanced policy for
$h = 1$ plays `true` with probability $2/3$ and `false` with probability $1/3$ at the root. For
the policy that always plays `true`, the sum over the states of level $1$ and the actions of its
ratios is $6$ against the balanced policy and $8$ against the uniform policy. -/
example :
    balanced P 1 0 (0 : L 0) true = 2 / 3 ∧ balanced P 1 0 (0 : L 0) false = 1 / 3 ∧
      ∑ x : L 1, ∑ a, ratio P (balanced P 1) alwaysTrue 1 x a = 6 ∧
      ∑ x : L 1, ∑ a, ratio P unif alwaysTrue 1 x a = 8 := by
  obtain ⟨c1, c2, c3⟩ := counts
  have hb : ∀ a, balanced P 1 0 (0 : L 0) a =
      (countAction P 0 0 (0 : L 0) a : ℝ) / count P 1 0 (0 : L 0) := by
    intro a
    simp [balanced, c1]
  refine ⟨by rw [hb, c1, c2]; norm_num, by rw [hb, c1, c3]; norm_num, ?_, ?_⟩
  · have h := (balanced_coverage P 1 (π := alwaysTrue) (fun k _ x a => by
      unfold alwaysTrue; split_ifs <;> norm_num)
      (fun k _ x => by simp [alwaysTrue])).2.2 (fun k hk x a => by
        obtain rfl : k = 0 := by omega
        obtain rfl : x = 0 := Fin.ext (by have := x.isLt; simp only [Fin.val_zero]; omega)
        cases a <;> decide) (fun k _ x => by simp [alwaysTrue])
    rw [h]
    norm_num
  · simp only [ratio, Fintype.sum_bool]
    simp [reach, P, alwaysTrue, unif, Fin.sum_univ_succ]
    norm_num

-- The balanced policy of the two-level example at the root.
private theorem balanced_root (a : Bool) :
    balanced P 1 0 (0 : L 0) a = if a then 2 / 3 else 1 / 3 := by
  obtain ⟨c1, c2, c3⟩ := counts
  cases a <;> simp [balanced, c1, c2, c3]

/-- **One play of the balanced policy.** In the same tree, with the weights $1/2, 1/2, 1$ of the
environment for the three states of level $1$, the policy that always plays `true` and the loss
$1$, the estimate from one play of the balanced policy has mean $1$ and second moment $3$, and the
bound on the second moment is $6$. -/
example :
    let w : L 1 → ℝ := ![1 / 2, 1 / 2, 1]
    let β := balanced P 1
    ∑ x : L 1, ∑ a, w x * (reach P β 1 x * β 1 x a) * (ratio P β alwaysTrue 1 x a * 1) =
        1 ∧
      ∑ x : L 1, ∑ a, w x * (reach P β 1 x * β 1 x a) * (ratio P β alwaysTrue 1 x a * 1) ^ 2 =
        3 ∧
      ∑ x : L 1, ∑ a, w x * (reach P β 1 x * β 1 x a) * (ratio P β alwaysTrue 1 x a * 1) ^ 2 ≤
        6 := by
  intro w β
  have hw : ∑ x, w x * reach P alwaysTrue 1 x ≤ 1 := by
    simp [w, reach, P, alwaysTrue, Fin.sum_univ_succ]
    norm_num
  obtain ⟨hmean, hsq⟩ := balanced_estimate P 1 (π := alwaysTrue) (fun k _ x a => by
      unfold alwaysTrue; split_ifs <;> norm_num) (fun k _ x => by simp [alwaysTrue])
    (w := w) (fun x => by fin_cases x <;> simp [w]) hw (ℓ := fun _ _ => 1)
    (fun _ _ => by simp)
  have hβ1 : ∀ (x : L 1) a, β 1 x a = 1 / 2 := fun x a => by simp [β, balanced]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmean]
    simp [w, reach, P, alwaysTrue, Fin.sum_univ_succ]
    norm_num
  · simp only [ratio, hβ1, Fintype.sum_bool]
    simp [w, reach, P, alwaysTrue, Fin.sum_univ_succ, β, balanced_root]
    norm_num
  · convert hsq using 1
    simp only [Fintype.card_fin, Fintype.card_bool]
    norm_num

/-- **One action.** For finite levels with a single action and a policy that gives it the weight
$1$, the sum over the states of level $h$ of the ratios against the balanced policy is at most
the number of states of level $h$. -/
example {X : ℕ → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    (parent : ∀ k, X (k + 1) → X k × Unit) (h : ℕ) (π : ∀ k, X k → Unit → ℝ)
    (hπ : ∀ k x, π k x () = 1) :
    ∑ x : X h, ratio parent (balanced parent h) π h x () ≤ Fintype.card (X h) := by
  have := (balanced_coverage parent h (π := π) (fun k _ x a => by rw [hπ]; norm_num)
    (fun k _ x => by simp [hπ])).2.1
  simpa using this

/-- **Level $0$.** For finite levels, a finite nonempty set $A$ of actions and a policy $\pi \ge 0$
that sums to one at every state, the balanced policy for $h = 0$ plays every action with
probability $1/|A|$ at level $0$, and the sum over the states of level $0$ and the actions of the
ratios of $\pi$ is $|X_0||A|$. -/
example {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {X : ℕ → Type*}
    [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)] (parent : ∀ k, X (k + 1) → X k × A)
    {π : ∀ k, X k → A → ℝ} (hπ0 : ∀ k x a, 0 ≤ π k x a) (hπ1 : ∀ k x, ∑ a, π k x a = 1) :
    (∀ (x : X 0) a, balanced parent 0 0 x a = 1 / Fintype.card A) ∧
      ∑ x : X 0, ∑ a, ratio parent (balanced parent 0) π 0 x a =
        Fintype.card (X 0) * Fintype.card A := by
  refine ⟨fun x a => by simp [balanced], ?_⟩
  exact (balanced_coverage parent 0 (fun k _ x a => hπ0 k x a)
    (fun k _ x => (hπ1 k x).le)).2.2 (fun k hk => absurd hk (Nat.not_lt_zero k))
    (fun k _ x => hπ1 k x)

/-- **Three actions, two levels, one path.** On the tree with one state per level in which only
the action $a_0$ of three leads on, for $h = 2$ and the policy that always plays $a_0$, the second
moment of the ratio at level $2$ is $27$ under the uniform policy and $3$ under the balanced
policy. -/
example (a₀ : Fin 3) :
    let parent : ∀ k, (fun _ : ℕ => Unit) (k + 1) → (fun _ : ℕ => Unit) k × Fin 3 :=
      fun _ _ => ((), a₀)
    let unif : ∀ k, (fun _ : ℕ => Unit) k → Fin 3 → ℝ := fun _ _ _ => 1 / 3
    let π : ∀ k, (fun _ : ℕ => Unit) k → Fin 3 → ℝ := fun _ _ a => if a = a₀ then 1 else 0
    let β := balanced (X := fun _ : ℕ => Unit) parent 2
    ∑ a, reach (X := fun _ : ℕ => Unit) parent unif 2 () * unif 2 () a *
          ratio (X := fun _ : ℕ => Unit) parent unif π 2 () a ^ 2 = 27 ∧
      ∑ a, reach (X := fun _ : ℕ => Unit) parent β 2 () * β 2 () a *
          ratio (X := fun _ : ℕ => Unit) parent β π 2 () a ^ 2 = 3 := by
  intro parent unif π β
  obtain ⟨-, -, h3, h4⟩ := uniform_vs_balanced a₀ 2
  simp only [Fintype.card_fin] at h3 h4
  norm_num at h3 h4
  exact ⟨h3, h4⟩

end MathlibExtTest.GameTheory.BalancedTreeExploration
