/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ErrorErasureCorrection

open MathlibExt.Combinatorics.Coding

-- At even distance two, one error can be detected, but not corrected.
private def C : Finset (Fin 2 → Bool) := {fun _ ↦ false, fun _ ↦ true}

example : DetectsErrors C 1 ∧ CorrectsErasures C 1 ∧ ¬ CorrectsErrors C 1 := by
  let a : C := ⟨fun _ ↦ false, by simp [C]⟩
  let b : C := ⟨fun _ ↦ true, by simp [C]⟩
  have h : IsLeast {k : ℕ | ∃ x y : C, x ≠ y ∧ hammingDist x.val y.val = k} 2 := by
    refine ⟨⟨a, b, by decide +revert, by decide +revert⟩, ?_⟩
    rintro _ ⟨x, y, hxy, rfl⟩
    have key : ∀ u v : C, u ≠ v → 2 ≤ hammingDist u.val v.val := by decide +kernel
    exact key x y hxy
  obtain ⟨hd, he, hc⟩ := error_erasure_thresholds C le_rfl h 1
  exact ⟨hd.2 (by decide), he.2 (by decide), fun hh ↦ (by decide : ¬1 ≤ (2-1)/2) (hc.1 hh)⟩
