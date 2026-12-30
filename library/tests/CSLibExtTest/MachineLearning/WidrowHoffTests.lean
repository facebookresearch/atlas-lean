/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.WidrowHoff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Tests for the Widrow–Hoff rule

* On the real line with constant input `1`, outcome `1`, start `0` and step `1`, the rule predicts
  `0` in the first round and `1` afterwards, so its loss over three rounds is `1`. The normalized
  bound against the comparator `1` gives `2`. With step `1/2` and `c = 1/2`, the general bound
  also gives `2`.
* In the plane, the normalized bound applies to every data sequence with inputs of norm at most
  `1`, against every comparator.
-/

open Finset Cslib.MachineLearning.WidrowHoff

namespace CSLibExtTest.MachineLearning.WidrowHoff

private noncomputable def lms (η : ℝ) : ℕ → ℝ :=
  ogdIter id (fun t w => (inner ℝ w ((fun _ => (1 : ℝ)) t) - (fun _ => (1 : ℝ)) t) •
    (fun _ => (1 : ℝ)) t) η 0

private theorem lms_one_zero : lms 1 0 = 0 := rfl

private theorem lms_one_succ (t : ℕ) : lms 1 (t + 1) = 1 := by
  induction t with
  | zero => simp [lms, ogdIter]
  | succ t ih =>
    change id (lms 1 (t + 1) - 1 • ((inner ℝ (lms 1 (t + 1)) (1 : ℝ) - 1) • (1 : ℝ))) = 1
    rw [ih]
    simp

-- The loss of the rule over three rounds is `1`.
example : ∑ t ∈ range 3, (inner ℝ (lms 1 t) (1 : ℝ) - 1) ^ 2 = 1 := by
  simp [Finset.sum_range_succ, lms_one_zero, lms_one_succ]

-- The normalized bound against the comparator `1`: the loss `1` is at most `4 · 0 + 2 · 1 = 2`.
example : ∑ t ∈ range 3, (inner ℝ (lms 1 t) (1 : ℝ) - 1) ^ 2 ≤ 2 := by
  have h := widrowHoff_loss_le_normalized (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (X := 1)
    one_pos 3 (fun t _ => by simp) 0 1
  simp only [one_pow, inv_one] at h
  have hl : ∑ t ∈ range 3, (inner ℝ (1 : ℝ) (1 : ℝ) - 1) ^ 2 = 0 := by simp
  rw [hl] at h
  have hlms : lms 1 = ogdIter id (fun t w => (inner ℝ w ((fun _ => (1 : ℝ)) t) -
      (fun _ => (1 : ℝ)) t) • (fun _ => (1 : ℝ)) t) 1 0 := rfl
  rw [hlms]
  simpa using h

-- The general bound with step `1/2` and `c = 1/2`, so that `η X² + c = 1 < 2`: the comparator `1`
-- has loss `0`, and the bound is `0 / (c κ) + 1 / (η κ) = 2` with `κ = 1`.
example : ∑ t ∈ range 3, (inner ℝ (lms (1 / 2) t) (1 : ℝ) - 1) ^ 2 ≤ 2 := by
  have h := widrowHoff_loss_le (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) (η := 1 / 2) (X := 1)
    (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num) 3 (fun t _ => by simp) 0 1
  have hl : ∑ t ∈ range 3, (inner ℝ (1 : ℝ) (1 : ℝ) - 1) ^ 2 = 0 := by simp
  rw [hl] at h
  have hlms : lms (1 / 2) = ogdIter id (fun t w => (inner ℝ w ((fun _ => (1 : ℝ)) t) -
      (fun _ => (1 : ℝ)) t) • (fun _ => (1 : ℝ)) t) (1 / 2) 0 := rfl
  rw [hlms]
  refine h.trans (le_of_eq ?_)
  norm_num

-- In the plane, the normalized bound for every data sequence with inputs of norm at most `1`.
example (x : ℕ → EuclideanSpace ℝ (Fin 2)) (y : ℕ → ℝ) (hx : ∀ t, ‖x t‖ ≤ 1)
    (u : EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    ∑ t ∈ range T,
        (inner ℝ (ogdIter id (fun t w => (inner ℝ w (x t) - y t) • x t) 1 0 t) (x t) - y t) ^ 2 ≤
      4 * ∑ t ∈ range T, (inner ℝ u (x t) - y t) ^ 2 + 2 * ‖u‖ ^ 2 := by
  have h := widrowHoff_loss_le_normalized x y (X := 1) one_pos T (fun t _ => hx t) 0 u
  simpa using h

end CSLibExtTest.MachineLearning.WidrowHoff
