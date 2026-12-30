/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LocallyConvex.FrechetCompletionWitness

/-! # Tests for the completion of a separating seminorm -/

open FrechetBanachProduct MathlibExt.Analysis.Normed.Lp.Compactness

example : cut 0 = 0 := by simp [cut, lpLift]

example (m : ℕ) : cut (m + 1) m = 1 / ((m : ℝ) + 1) ∧ cut m m = 0 := by
  simp [cut, lpLift_apply, a]

-- The coordinate is injective and has dense range, but it misses points of its completion.
example : Function.Injective (coordinate (family 0)) ∧ DenseRange (coordinate (family 0)) ∧
    ¬Function.Surjective (coordinate (family 0)) := by
  obtain ⟨-, hker, -, -, -, -, -, hd, hn⟩ := completionWitness
  exact ⟨fun x y h => sub_eq_zero.mp (hker _ ((coordinate_eq_iff _ x y).mp h)), hd, hn⟩
