/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.HankelDeterminantUnivalentAMR22Problem6014
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.HankelDeterminantUnivalentAMR22Problem6014Wanted
open MathlibExt.Analysis.UnivalentClassSShared
open MathlibExt.Analysis.PolyaSchoenbergConvolutionAMR22Problem6009Wanted (taylorCoeff)

example (f : ℂ → ℂ) (n : ℕ) :
    hankelDet f 2 n = taylorCoeff f n * taylorCoeff f (n + 2) - taylorCoeff f (n + 1) ^ 2 := by
  simp [hankelDet, Matrix.det_fin_two, sq, Nat.add_assoc]

example : ∃ β : ℝ, 1 / 4000 < β ∧ ∀ f : ℂ → ℂ, IsNormalizedUnivalent f →
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ‖hankelDet f 2 n‖ ≤ C * (n : ℝ) ^ (1 / 2 - 2 * β) := by
  obtain ⟨β, hβ, h⟩ := hankelDeterminantBound_holds
  refine ⟨β, hβ, fun f hf => ?_⟩
  simpa only [Nat.cast_ofNat, show (3 : ℝ) / 2 - 2 / 2 = 1 / 2 by norm_num] using
    h 2 le_rfl f hf
