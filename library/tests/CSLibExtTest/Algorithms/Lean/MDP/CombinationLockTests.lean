/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.CombinationLock
import Mathlib.Tactic.NormNum

/-!
# Tests for the combination lock

* A lock of length $20$: random exploration with probability $1/2$ has opened it within $100\,000$
  steps with probability less than $0.0477$; the learner that remembers opens every lock of length
  $20$ within $230$ steps, and the lock whose secret action is always $\mathrm{true}$ exactly at
  step $230$.
* A lock of length $3$ with the secret actions $\mathrm{true}, \mathrm{false}, \mathrm{true}$: the
  learner that remembers opens it at step $7 = 3 + 1 + 3$, not before.
* A lock of length $2$ and three steps: $3$ of the $8$ action sequences open it, for two different
  secrets, and the probability $3/8$ for $q = 1/2$ equals the bound $(1/2)^2(1 + 1/2)$.
* Locks of length $3$: against every deterministic learner some lock is not opened within fewer than
  $9$ steps.

Every hypothesis of the theorems used is proved in the examples; the learner in the last example is
arbitrary.
-/

namespace CSLibExtTest.CombinationLock

open Finset Cslib.Algorithms.Lean.MDP.CombinationLock
open Cslib.Algorithms.Lean.SortingNetworks.Bitonic (extendFalse)

/-- A lock of length `20` after `100000` steps of random exploration with `q = 1/2`: the lock is
open with probability less than `0.0477`. -/
example : openMass 20 100000 (1 / 2) < 0.0477 := by
  have h := (random_exploration 20 100000 (q := 1 / 2) (by norm_num) (by norm_num)).2.1
    (by norm_num)
  refine h.trans_lt ?_
  norm_num

/-- A lock of length `20`: the memory learner opens every lock within `230` steps, and the lock
whose secret action is always `true` exactly at step `230`. -/
example : (∀ c : ℕ → Bool, ∃ k ≤ 230, (run 20 memoryLearner c k).2 = 20) ∧
    (run 20 memoryLearner (fun _ ↦ true) 230).2 = 20 ∧
    ∀ k < 230, (run 20 memoryLearner (fun _ ↦ true) k).2 ≠ 20 := by
  have h230 : 20 * (20 + 3) / 2 = 230 := by norm_num
  have hsum : 20 + ∑ i ∈ range 20, (if (fun _ ↦ true : ℕ → Bool) i then i + 1 else 0) = 230 := by
    simp [sum_range_succ]
  refine ⟨fun c ↦ ?_, ?_, ?_⟩
  · obtain ⟨h1, -, h3, -⟩ := memory_steps 20 c
    exact ⟨_, h230 ▸ h3, h1⟩
  · have := (memory_steps 20 (fun _ ↦ true)).1
    rwa [hsum] at this
  · have := (memory_steps 20 (fun _ ↦ true)).2.1
    rwa [hsum] at this

/-- A lock of length `3` whose secret actions are `true, false, true`: the memory learner opens it
at step `7 = 3 + 1 + 3`, not before. -/
example : (run 3 memoryLearner (fun i ↦ i != 1) 7).2 = 3 ∧
    ∀ k < 7, (run 3 memoryLearner (fun i ↦ i != 1) k).2 ≠ 3 := by
  decide

/-- Two steps of the lock of length `2` within three steps: `3` of the `8` action sequences open
it, for the secret actions `true, true` and for `false, true`, so random exploration with
probability `1/2` opens it with probability `3/8`, which is the bound `(1/2)^2 (1 + 1/2)`. -/
example : #{ω : Fin 3 → Bool | lockState 2 (fun _ ↦ true) (extendFalse ω) 3 = 2} = 3 ∧
    #{ω : Fin 3 → Bool | lockState 2 (fun i ↦ i != 0) (extendFalse ω) 3 = 2} = 3 ∧
    openMass 2 3 (1 / 2) = 3 / 8 ∧
    (1 / 2 : ℝ) ^ 2 * (1 + ((3 - 2 : ℕ) : ℝ) * (1 - 1 / 2)) = 3 / 8 := by
  have h1 : #{ω : Fin 3 → Bool | lockState 2 (fun _ ↦ true) (extendFalse ω) 3 = 2} = 3 := by decide
  refine ⟨h1, by decide, ?_, by norm_num⟩
  have := (random_exploration 2 3 (q := 1 / 2) (by norm_num) (by norm_num)).2.2 (fun _ ↦ true)
  rw [← this, h1]
  norm_num

/-- Locks of length `3`: against every deterministic learner some lock stays closed during the
first `8` steps, one fewer than `3 · 6 / 2 = 9`. -/
example (L : Learner) : ∃ c : ℕ → Bool, ∀ k < 9, (run 3 L c k).2 ≠ 3 :=
  exists_lock_not_opened 3 L

end CSLibExtTest.CombinationLock
