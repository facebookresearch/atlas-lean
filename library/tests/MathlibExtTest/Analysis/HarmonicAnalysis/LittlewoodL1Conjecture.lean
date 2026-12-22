/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HarmonicAnalysis.LittlewoodL1Conjecture

/-! # Tests for the Littlewood lower bound -/

open MathlibExt.Analysis.LittlewoodL1ConjectureWanted

example : 0 < ∫ x in (0 : ℝ)..(2 * Real.pi), |Real.cos x| := by
  obtain ⟨c, _, h⟩ := conjecture_holds
  have h₁ := h 1 (by decide) (fun _ => 1) (by simp) (fun _ _ _ => Subsingleton.elim _ _)
  simpa using h₁
