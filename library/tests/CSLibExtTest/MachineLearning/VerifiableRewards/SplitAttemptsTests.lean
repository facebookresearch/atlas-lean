/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.VerifiableRewards.SplitAttempts

/-!
# Splitting the attempts between strategies: tests

Two equally likely problems and two strategies, each solving its own problem surely and always
failing on the other:

* any number `N ≥ 1` of attempts of one strategy fails with probability `1/2`, while one attempt
  of each never fails;
* alternating between the strategies is a greedy choice at every step and gives zero failure
  probability after two attempts.
-/

public section

namespace CSLibExtTest.MachineLearning.VerifiableRewards.SplitAttemptsTests

open Cslib.MachineLearning.VerifiableRewards.SplitAttempts

/-- Two equally likely problems. -/
noncomputable def prob : Bool → ℝ := fun _ ↦ 1 / 2

/-- The strategy `a` solves the problem `a` surely and never solves the other one. -/
noncomputable def fail : Bool → Bool → ℝ := fun a x ↦ if a = x then 0 else 1

-- The failure probability of an allocation is `(0 ^ n true + 0 ^ n false) / 2`.
theorem failureProb_eq (n : Bool → ℕ) :
    failureProb prob fail n = ((0 : ℝ) ^ n true + 0 ^ n false) / 2 := by
  simp [failureProb, prob, fail]
  ring

-- Any number `N ≥ 1` of attempts of the first strategy fails half of the time.
example (N : ℕ) (hN : 1 ≤ N) : failureProb prob fail (fun a ↦ if a then N else 0) = 1 / 2 := by
  rw [failureProb_eq]
  simp [zero_pow (by omega : N ≠ 0)]

-- One attempt of each strategy never fails.
example : failureProb prob fail (fun _ ↦ 1) = 0 := by
  rw [failureProb_eq]
  simp

/-- A greedy sequence of allocations: the strategies alternate, starting with the first. -/
def alternate (t : ℕ) : Bool → ℕ := fun a ↦ if a then (t + 1) / 2 else t / 2

-- The alternating allocations are greedy.
theorem alternate_greedy (t : ℕ) : ∃ a, alternate (t + 1) = addAttempt (alternate t) a ∧
    ∀ b, failureProb prob fail (alternate (t + 1)) ≤
      failureProb prob fail (addAttempt (alternate t) b) := by
  classical
  refine ⟨decide (t % 2 = 0), ?_, fun b ↦ ?_⟩
  · funext b
    simp only [addAttempt, Pi.add_apply, Pi.single_apply, alternate]
    cases b <;> by_cases h : t % 2 = 0 <;> simp [h] <;> omega
  · rw [failureProb_eq, failureProb_eq]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · cases b <;> simp [alternate, addAttempt]
    · have h1 : (t + 1 + 1) / 2 ≠ 0 := by omega
      have h2 : (t + 1) / 2 ≠ 0 := by omega
      simp only [alternate, ↓reduceIte, Bool.false_eq_true, zero_pow h1, zero_pow h2, add_zero,
        zero_div]
      positivity

-- After two alternating attempts success is certain. The greedy bound guarantees only a success
-- probability of at least `3/4`.
example : failureProb prob fail (alternate 2) = 0 ∧
    (3 / 4 : ℝ) ≤ 1 - failureProb prob fail (alternate 2) := by
  refine ⟨by rw [failureProb_eq]; simp [alternate], ?_⟩
  have h := (greedy_failureProb prob fail (fun _ ↦ by norm_num [prob])
    (by simp [prob]) (fun a x ↦ by unfold fail; split_ifs <;> norm_num)
    (fun a x ↦ by unfold fail; split_ifs <;> norm_num) alternate alternate_greedy 2
    (fun _ ↦ 1) (by simp)).1
  have h0 : failureProb prob fail (fun _ ↦ 1) = 0 := by
    rw [failureProb_eq]
    simp
  rw [h0] at h
  norm_num at h
  linarith

end CSLibExtTest.MachineLearning.VerifiableRewards.SplitAttemptsTests
