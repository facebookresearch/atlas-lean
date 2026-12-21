/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BlockSwitchingCost
import Mathlib.Tactic

/-!
# Tests for block policies with switching costs

* A policy that alternates between two experts at every round, run in blocks of two rounds over
  five rounds, changes its decision exactly twice, the bound `⌊(5 - 1) / 2⌋ = 2`.
* The block length `⌈T ^ (1/3)⌉` is positive and lies between `T ^ (1/3)` and `T ^ (1/3) + 1`,
  so the second theorem applies to it.
-/

open Cslib.MachineLearning.OnlineExperts Convexity Finset MathlibExt.GameTheory.Regret

-- A policy that plays `true` at even rounds and `false` at odd rounds.
private noncomputable def alternate : Policy Bool :=
  fun t _ => StdSimplex.single (decide (t % 2 = 0))

private theorem decision_alternate (l : ℕ → Bool → Set.Icc (0 : ℝ) 1) (t : ℕ) :
    decision (blockPolicy 2 alternate) l t = StdSimplex.single (decide (t / 2 % 2 = 0)) := rfl

open scoped Classical in
-- In blocks of two over five rounds, the decision changes at rounds 2 and 4 only.
example (l : ℕ → Bool → Set.Icc (0 : ℝ) 1) :
    #{t ∈ range (5 - 1) | decision (blockPolicy 2 alternate) l (t + 1) ≠
      decision (blockPolicy 2 alternate) l t} = (5 - 1) / 2 := by
  have key : ∀ t, decision (blockPolicy 2 alternate) l (t + 1) ≠
      decision (blockPolicy 2 alternate) l t ↔ ((t + 1) / 2 % 2 = 0 ↔ ¬ t / 2 % 2 = 0) := by
    intro t
    rw [decision_alternate, decision_alternate, StdSimplex.single_injective.ne_iff]
    by_cases h1 : (t + 1) / 2 % 2 = 0 <;> by_cases h2 : t / 2 % 2 = 0 <;> simp [h1, h2]
  rw [show range (5 - 1) = {0, 1, 2, 3} from rfl]
  simp only [filter_insert, filter_singleton, key]
  norm_num

-- The block length `⌈T ^ (1/3)⌉` satisfies the hypotheses of the second theorem.
example {T : ℕ} (hT : 1 ≤ T) :
    0 < ⌈(T : ℝ) ^ (1 / 3 : ℝ)⌉₊ ∧ (T : ℝ) ^ (1 / 3 : ℝ) ≤ ⌈(T : ℝ) ^ (1 / 3 : ℝ)⌉₊ ∧
      (⌈(T : ℝ) ^ (1 / 3 : ℝ)⌉₊ : ℝ) ≤ (T : ℝ) ^ (1 / 3 : ℝ) + 1 := by
  have hx : 1 ≤ (T : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
  refine ⟨Nat.ceil_pos.2 (by linarith), Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le⟩

-- With that block length, the bound of the second theorem.
example {X : Type} [Fintype X] [Nonempty X] (H : Policy X) (C : ℝ)
    (hH : ∀ (l' : ℕ → X → Set.Icc (0 : ℝ) 1) (K : ℕ),
      externalRegret (fun (t : Fin K) x => (decision H l' t.val).weights x)
        (fun t x => (l' t.val x : ℝ)) ≤ C * √K)
    (l : ℕ → X → Set.Icc (0 : ℝ) 1) {T : ℕ} (hT : 1 ≤ T) (m : ℕ) [NeZero m]
    (hm : m = ⌈(T : ℝ) ^ (1 / 3 : ℝ)⌉₊) {c : ℝ} (hc : 0 ≤ c) :
    expectedLoss (fun (t : Fin T) x => (decision (blockPolicy m H) l t.val).weights x)
        (fun t x => (l t.val x : ℝ)) ≤
      bestLoss l T + (√2 * C + c) * (T : ℝ) ^ (2 / 3 : ℝ) + (T : ℝ) ^ (1 / 3 : ℝ) := by
  classical
  have hx : 1 ≤ (T : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hT) (by norm_num)
  have h := block_switching_loss_bound_rpow H C hH l m (by rw [hm]; exact Nat.le_ceil _)
    (by rw [hm]; exact (Nat.ceil_lt_add_one (by linarith)).le) hc
  have hN : (0 : ℝ) ≤ c * #{t ∈ range (T - 1) |
      decision (blockPolicy m H) l (t + 1) ≠ decision (blockPolicy m H) l t} :=
    mul_nonneg hc (Nat.cast_nonneg _)
  linarith
