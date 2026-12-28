/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.DriftDiffusion

/-! # Tests for `Domains.Economics.DriftDiffusion` -/

namespace DomainsTest.Economics.DriftDiffusion

open Domains.Economics.DriftDiffusion
open scoped NNReal

/-- Densities in a constant ratio `2 : 1` give constant accuracy `2/3` for `l`. -/
example : HasConstantAccuracy (accuracy true (fun _ => 2) (fun _ => 1)) :=
  ⟨2 / 3, fun t _ => by norm_num [accuracy]⟩

/-- Constant accuracy is both increasing and decreasing. -/
example : HasIncreasingAccuracy (accuracy true (fun _ => 2) (fun _ => 1)) ∧
    HasDecreasingAccuracy (accuracy true (fun _ => 2) (fun _ => 1)) := by
  constructor <;> intro s _ t _ _ <;> simp [accuracy]

/-- Densities `gL = t` and `gR = 1` give strictly increasing accuracy `t / (t + 1)` for `l`, so
accuracy is increasing and not decreasing. -/
example : HasIncreasingAccuracy (accuracy true (fun t => (t : ℝ)) (fun _ => 1)) ∧
    ¬ HasDecreasingAccuracy (accuracy true (fun t => (t : ℝ)) (fun _ => 1)) := by
  constructor
  · intro s hs t ht hst
    simp only [accuracy, ↓reduceIte]
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
    have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro h
    have := h (show (1 : ℝ≥0) ∈ Set.Ioi 0 by simp) (show (2 : ℝ≥0) ∈ Set.Ioi 0 by simp)
      (by norm_num)
    norm_num [accuracy] at this

/-- The accuracies of the two alternatives add up to one. -/
example (t : ℝ≥0) :
    accuracy true (fun _ => 2) (fun _ => 1) t + accuracy false (fun _ => 2) (fun _ => 1) t = 1 :=
  accuracy_add_accuracy_not true (by norm_num)

end DomainsTest.Economics.DriftDiffusion
