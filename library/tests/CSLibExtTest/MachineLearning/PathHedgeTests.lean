/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.PathHedge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for exponential weights over all paths

* Two steps, two states and the actions false and true, with a merge: at the level $0$ from the
  state false, the action $a$ leads to the state $a$; at the level $1$ every action leads to the
  state false. With the losses $0, 1$ at the level $0$, $0, 1$ at the state false and $1, 1$ at
  the state true of the level $1$, and the rate $\log 2$: the normalizers are $3/2$ and $1$ at the
  level $1$ and $2$ at the start, the first action has the law $(3/4, 1/4)$, the second $(2/3, 1/3)$
  after false and $(1/2, 1/2)$ after true, and the plans (false, false), (false, true),
  (true, false) and (true, true) have the probabilities $1/2, 1/4, 1/8, 1/8$.
* On the same example the expected loss is $3/4$, the masses after one step are $3/4$ and $1/4$,
  and the bounds of `softMin_le` hold with the normalizer $2$.
* No step: the normalizer is $1$ and the only plan has probability $1$.
* One action: $-\log Z / \eta$ is the loss of the only plan.
-/

namespace CSLibExtTest.MachineLearning.PathHedge

open Finset
open Real (log exp)
open Cslib.MachineLearning.PathHedge

/-- **The next states of the example.** At the level $0$ the action $a$ leads to the state $a$;
at every other level every action leads to the state false. -/
def next : ℕ → Bool → Bool → Bool
  | 0, _, a => a
  | _ + 1, _, _ => false

/-- **The losses of the example.** At the level $0$: $0$ for false and $1$ for true; at the level
$1$: $0$ and $1$ at the state false and $1, 1$ at the state true; $0$ elsewhere. -/
def loss : ℕ → Bool → Bool → ℝ
  | 0, _, a => if a then 1 else 0
  | 1, s, a => if s then 1 else if a then 1 else 0
  | _ + 2, _, _ => 0

-- `e^{-log 2} = 1/2`.
private theorem exp_neg_log_two : exp (-log 2) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

-- The normalizers at the level `1`.
private theorem partition_one_false : partition next loss (log 2) 1 1 false = 3 / 2 := by
  norm_num [partition, loss, next, exp_neg_log_two]

private theorem partition_one_true : partition next loss (log 2) 1 1 true = 1 := by
  norm_num [partition, loss, next, exp_neg_log_two]

private theorem partition_two : partition next loss (log 2) 2 0 false = 2 := by
  rw [partition, Fintype.sum_bool]
  change exp (-(log 2 * loss 0 false true)) * partition next loss (log 2) 1 1 true +
    exp (-(log 2 * loss 0 false false)) * partition next loss (log 2) 1 1 false = 2
  rw [partition_one_true, partition_one_false]
  norm_num [loss, exp_neg_log_two]

/-- **The normalizers of the example.** They are $2$ at the start, and $3/2$ and $1$ at the
states false and true of the level $1$. -/
theorem example_partition :
    partition next loss (log 2) 2 0 false = 2 ∧ partition next loss (log 2) 1 1 false = 3 / 2 ∧
    partition next loss (log 2) 1 1 true = 1 :=
  ⟨partition_two, partition_one_false, partition_one_true⟩

/-- **The laws of the actions of the example.** The first action has the law $(3/4, 1/4)$ on
(false, true); the second has the law $(2/3, 1/3)$ at the state false and $(1/2, 1/2)$ at the state
true. -/
theorem example_stepProb :
    stepProb next loss (log 2) 1 0 false false = 3 / 4 ∧
    stepProb next loss (log 2) 1 0 false true = 1 / 4 ∧
    stepProb next loss (log 2) 0 1 false false = 2 / 3 ∧
    stepProb next loss (log 2) 0 1 false true = 1 / 3 ∧
    stepProb next loss (log 2) 0 1 true false = 1 / 2 ∧
    stepProb next loss (log 2) 0 1 true true = 1 / 2 := by
  have h0 : partition next loss (log 2) 0 2 false = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change exp (-(log 2 * loss 0 false false)) * partition next loss (log 2) 1 1 false /
      partition next loss (log 2) 2 0 false = 3 / 4
    rw [partition_one_false, partition_two]
    norm_num [loss]
  · change exp (-(log 2 * loss 0 false true)) * partition next loss (log 2) 1 1 true /
      partition next loss (log 2) 2 0 false = 1 / 4
    rw [partition_one_true, partition_two]
    norm_num [loss, exp_neg_log_two]
  · change exp (-(log 2 * loss 1 false false)) * partition next loss (log 2) 0 2 false /
      partition next loss (log 2) 1 1 false = 2 / 3
    rw [partition_one_false, h0]
    norm_num [loss]
  · change exp (-(log 2 * loss 1 false true)) * partition next loss (log 2) 0 2 false /
      partition next loss (log 2) 1 1 false = 1 / 3
    rw [partition_one_false, h0]
    norm_num [loss, exp_neg_log_two]
  · change exp (-(log 2 * loss 1 true false)) * partition next loss (log 2) 0 2 false /
      partition next loss (log 2) 1 1 true = 1 / 2
    rw [partition_one_true, h0]
    norm_num [loss, exp_neg_log_two]
  · change exp (-(log 2 * loss 1 true true)) * partition next loss (log 2) 0 2 false /
      partition next loss (log 2) 1 1 true = 1 / 2
    rw [partition_one_true, h0]
    norm_num [loss, exp_neg_log_two]

/-- **The probabilities of the plans of the example.** The plans (false, false),
(false, true), (true, false) and (true, true) have the probabilities $1/2$, $1/4$, $1/8$ and
$1/8$. -/
theorem example_planProb :
    planProb next loss (log 2) 2 0 false ![false, false] = 1 / 2 ∧
    planProb next loss (log 2) 2 0 false ![false, true] = 1 / 4 ∧
    planProb next loss (log 2) 2 0 false ![true, false] = 1 / 8 ∧
    planProb next loss (log 2) 2 0 false ![true, true] = 1 / 8 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := example_stepProb
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [planProb, Fin.tail, Matrix.cons_val_zero, Matrix.cons_val_succ, next, p1, p2, p3,
      p4, p5, p6] <;> norm_num

/-- **The expected loss and the masses of the example.** The masses after one step are $3/4$ at
the state false and $1/4$ at the state true, and the expected loss of a plan drawn action by
action is $3/4$. -/
theorem example_expected_loss :
    occupancy next loss (log 2) 2 0 (fun s => if s = false then 1 else 0) 1 false = 3 / 4 ∧
    occupancy next loss (log 2) 2 0 (fun s => if s = false then 1 else 0) 1 true = 1 / 4 ∧
    ∑ a : Fin 2 → Bool, planProb next loss (log 2) 2 0 false a * planLoss next loss 2 0 false a =
      3 / 4 := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := example_stepProb
  have hocc : ∀ s', occupancy next loss (log 2) 2 0 (fun s => if s = false then 1 else 0) 1 s' =
      if s' = false then 3 / 4 else 1 / 4 := by
    intro s'
    cases s' <;>
      simp [occupancy, next, p1, p2]
  refine ⟨by rw [hocc]; rfl, by rw [hocc]; simp, ?_⟩
  have h := sum_planProb_mul_planLoss next loss loss (log 2) 2 0
    (fun s => if s = false then 1 else 0)
  simp only [Fintype.sum_bool, Bool.true_eq_false, ↓reduceIte, zero_mul, zero_add, one_mul] at h
  rw [h, sum_range_succ, sum_range_one]
  simp only [hocc]
  simp only [occupancy, Bool.true_eq_false, ↓reduceIte, Nat.reduceSub, Nat.reduceAdd, zero_add,
    p1, p2, p3, p4, p5, p6, loss, Bool.false_eq_true]
  norm_num

/-- **The soft minimum on the example.** With the rate $\log 2$ and the normalizer $2$, the
bounds read $m - 2 \log 2 / \log 2 \le -\log 2 / \log 2 \le m$, where $m$ is the least loss of a
plan. -/
theorem example_softMin :
    univ.inf' univ_nonempty (planLoss next loss 2 0 false) - 2 * log 2 / log 2 ≤
      -(log 2 / log 2) ∧ -(log 2 / log 2) ≤ univ.inf' univ_nonempty (planLoss next loss 2 0 false)
    := by
  have h := softMin_le next loss (Real.log_pos (by norm_num : (1 : ℝ) < 2)) 2 0 false
  rw [example_partition.1, Fintype.card_bool] at h
  push_cast at h
  exact h

/-- **No step.** With no step left the normalizer is $1$ and the only plan has probability $1$. -/
theorem no_step {S A : Type*} [Fintype A] (f : ℕ → S → A → S) (L : ℕ → S → A → ℝ) (η : ℝ) (h : ℕ)
    (s : S) (a : Fin 0 → A) : partition f L η 0 h s = 1 ∧ planProb f L η 0 h s a = 1 :=
  ⟨rfl, rfl⟩

/-- **One action.** With one action and a rate $\eta > 0$, $-\log Z_n(h, s) / \eta$ is the loss of
the only plan. -/
theorem one_action {S : Type*} (f : ℕ → S → Unit → S) (L : ℕ → S → Unit → ℝ) {η : ℝ} (hη : 0 < η)
    (n h : ℕ) (s : S) :
    -(log (partition f L η n h s) / η) = planLoss f L n h s (fun _ => ()) := by
  have hb := softMin_le f L hη n h s
  have hinf : univ.inf' univ_nonempty (planLoss f L n h s) = planLoss f L n h s (fun _ => ()) := by
    apply le_antisymm (inf'_le _ (mem_univ _))
    exact le_inf' _ _ fun a _ => le_of_eq (congrArg _ (Subsingleton.elim _ _))
  rw [hinf, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero, zero_div, sub_zero] at hb
  exact le_antisymm hb.2 hb.1

end CSLibExtTest.MachineLearning.PathHedge
