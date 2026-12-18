/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StrictCompetitionAffine
import Mathlib.Tactic

open Convexity MathlibExt.GameTheory.StrictCompetition MathlibExt.GameTheory.LemkeHowsonWanted

-- Squaring these four nonnegative entries preserves every pure ranking, but some two
-- independent mixed profiles distinguish the tables. No correlated lotteries are needed.
private def A : Fin 2 → Fin 2 → ℝ := !![0, 1; 2, 3]
private def B : Fin 2 → Fin 2 → ℝ := !![0, 1; 4, 9]

example : (∀ i j k l, A i j ≤ A k l ↔ B i j ≤ B k l) ∧
    ¬ (∀ (x x' : StdSimplex ℝ (Fin 2)) (y y' : StdSimplex ℝ (Fin 2)),
      bilinPayoff A x y ≤ bilinPayoff A x' y' ↔ bilinPayoff B x y ≤ bilinPayoff B x' y') := by
  constructor
  · intro i j k l; fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [A,B]
  · intro h; obtain ⟨c,d,_,e⟩ := affine_of_mixed_order A B h
    have h₀ := e 0 0; have h₁ := e 0 1; have h₂ := e 1 0
    norm_num [A,B] at h₀ h₁ h₂; linarith
