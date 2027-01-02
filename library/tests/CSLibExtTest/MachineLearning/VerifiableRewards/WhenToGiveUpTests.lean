/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.WhenToGiveUp
import Mathlib.Tactic.NormNum

/-!
# Tests for giving up after failures

* One problem of success probability `1/2`, reward `3` and cost `1`: the value is
  `1 - (1/2)^m`, which never decreases; two attempts take `3/2` attempts on average.
* The example of a problem that is possible or impossible with probability `1/2` each.
* No cost and nonnegative reward: the value is nondecreasing in the finite attempt limit.
* A problem solved by every attempt: the value is `R - c` after one attempt.
* A problem that cannot be solved: with cost `1` every finite attempt limit has value at most `0`.
* A problem solved on every attempt or impossible with probability `1/2` each: the bounds by the
  informed value and by the value at the mean success probability.
* The density prior with `b = 1`, `R = 2` and `c = 1`: not trying at all is best.
-/

open Finset
open Cslib.MachineLearning.VerifiableRewards
open Cslib.MachineLearning.VerifiableRewards.WhenToGiveUp

namespace CSLibExtTest.MachineLearning.VerifiableRewards.WhenToGiveUp

/-! ### One problem -/

-- With success probability `1/2`, reward `3` and cost `1`, the value is `1 - (1/2)^m` and never
-- decreases.
example :
    (∀ m, giveUpValue 3 1 (allFail (fun _ : Unit ↦ (1 : ℝ)) fun _ ↦ 1 / 2) m = 1 - (1 / 2) ^ m) ∧
      Monotone (giveUpValue 3 1 (allFail (fun _ : Unit ↦ (1 : ℝ)) fun _ ↦ 1 / 2)) := by
  obtain ⟨-, h1, h2, -⟩ := giveUpValue_of_known_difficulty (ω := fun _ : Unit ↦ (1 : ℝ))
    (by simp) 3 1 (1 / 2)
  refine ⟨fun m ↦ ?_, h2 (by norm_num) (by norm_num) (by norm_num)⟩
  rw [h1 (by norm_num) m, passAtK]
  norm_num

-- Two attempts at most take `3/2` attempts on average, and solve with probability `3/4`.
example :
    1 - allFail (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1 / 2) 2 = 3 / 4 ∧
      ∑ k ∈ range 2, allFail (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ 1 / 2) k = 3 / 2 := by
  obtain ⟨h1, h2⟩ := giveUpValue_eq_mean (ω := fun _ : Unit ↦ (1 : ℝ)) (p := fun _ ↦ 1 / 2)
    (by simp) 2
  rw [h1, h2]
  simp [sum_range_succ]
  norm_num

/-! ### Possible or impossible -/

-- The values `0, 3/2, 2, 2, 7/4` and the best numbers `2` and `3` of failures.
example :
    let V := giveUpValue 10 1
      (allFail (fun b : Bool ↦ if b then 1 / 2 else 1 / 2) (fun b ↦ if b then 1 / 2 else 0))
    V 0 = 0 ∧ V 1 = 3 / 2 ∧ V 2 = 2 ∧ V 3 = 2 ∧ V 4 = 7 / 4 ∧ V 1 < 2 ∧ V 4 < 2 := by
  intro V
  have h := possible_or_impossible.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [V, h] <;> norm_num

/-! ### No cost -/

-- With zero cost and nonnegative reward the value is nondecreasing in the finite attempt limit.
example {ι : Type} [Fintype ι] {ω p : ι → ℝ} (hω : ∀ x, 0 ≤ ω x) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) {R : ℝ} (hR : 0 ≤ R) : Monotone (giveUpValue R 0 (allFail ω p)) := by
  obtain ⟨-, hf0, hf1, hf2, -⟩ := next_attempt_less_promising hω hp0 hp1 R 0
  refine (stop_at_first_unprofitable_attempt hf0 hf1 hf2 hR 0).2.2 fun m ↦ ?_
  simp only [zero_mul, sub_zero]
  exact mul_nonneg hR (sub_nonneg.2 (hf1 m))

/-! ### Every attempt solves -/

-- With success probability `1`, the value is `R - c` after one attempt or more.
example (R c : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    giveUpValue R c (allFail (fun _ : Unit ↦ (1 : ℝ)) fun _ ↦ 1) m = R - c := by
  obtain ⟨-, h1, -, -⟩ := giveUpValue_of_known_difficulty (ω := fun _ : Unit ↦ (1 : ℝ))
    (by simp) R c 1
  rw [h1 one_ne_zero m, passAtK, sub_self, zero_pow (by omega)]
  ring

/-! ### A problem that cannot be solved -/

-- With success probability `0` and cost `1`, every finite attempt limit has value at most `0`.
example (R : ℝ) (m : ℕ) :
    giveUpValue R 1 (allFail (fun _ : Unit ↦ (1 : ℝ)) fun _ ↦ 0) m ≤ 0 := by
  obtain ⟨-, -, -, h⟩ := giveUpValue_of_known_difficulty (ω := fun _ : Unit ↦ (1 : ℝ))
    (by simp) R 1 0
  exact h le_rfl zero_le_one (by norm_num) m

/-! ### What uncertainty costs -/

-- A problem solved by every attempt or impossible, with weights `1/2`, reward `4` and cost `1`:
-- every number of attempts is worth at most `3/2`, the value when the kind is seen first, and
-- at most `2`, the value for the mean success probability `1/2`.
example (m : ℕ) :
    giveUpValue 4 1 (allFail (fun _ : Bool ↦ (1 / 2 : ℝ)) fun b ↦ if b then 1 else 0) m ≤ 3 / 2 ∧
      giveUpValue 4 1 (allFail (fun _ : Bool ↦ (1 / 2 : ℝ)) fun b ↦ if b then 1 else 0) m ≤ 2 := by
  obtain ⟨h1, -, h3⟩ := cost_of_uncertainty (ω := fun _ : Bool ↦ (1 / 2 : ℝ))
    (p := fun b ↦ if b then 1 else 0) (fun _ ↦ by norm_num) (by simp)
    (fun b ↦ by cases b <;> simp) (fun b ↦ by cases b <;> simp) (by norm_num : (0 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 1) m
  refine ⟨h1.trans_eq (by simp; norm_num), (h3 (by simp)).trans_eq ?_⟩
  simp
  norm_num

/-! ### The density prior -/

-- With `b = 1`, `R = 2` and `c = 1`, the number `⌈bR/c - b - 1⌉₊` is `0`: not trying at all is
-- best, and it is worth `0`.
example (n : ℕ) :
    giveUpValue 2 1 (fun k ↦ ∏ j ∈ range k, ((j : ℝ) + 1) / (1 + j + 1)) n ≤ 0 := by
  have h := (give_up_with_density_prior (b := 1) one_pos).2.2.2.2 (R := 2) (c := 1)
    (by norm_num) one_pos n
  have h0 : ⌈(1 : ℝ) * 2 / 1 - 1 - 1⌉₊ = 0 := by norm_num
  rw [h0] at h
  refine h.trans_eq ?_
  simp [giveUpValue]

end CSLibExtTest.MachineLearning.VerifiableRewards.WhenToGiveUp
