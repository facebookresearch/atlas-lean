/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.LargeAlphabetRandomDistance
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace LargeAlphabetDistanceTest
open Cslib.CodingTheory.LargeAlphabetDistance Finset Matrix Module
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

-- At three positions over five symbols, a one-dimensional encoder has two zeros precisely
-- when its generating column has weight zero or one. Include the all-zero matrix as a failure.
example : (bad (ZMod 5) 3 1 2).card = 13 ∧
    Fintype.card (Matrix (Fin 3) (Fin 1) (ZMod 5)) = 125 := by
  decide +kernel

-- An actual generator that sends every message to three identical symbols; it is good for
-- the two-agreement cutoff. The theorem recovers actual rank from that event.
private def rep : Matrix (Fin 3) (Fin 1) (ZMod 5) := fun _ _ ↦ 1
example : finrank (ZMod 5) rep.mulVecLin.range = 1 ∧ ∀ x y, x ≠ y →
    1 < hammingDist (rep *ᵥ x) (rep *ᵥ y) :=
  (good_parameters rep (by decide : 2 ≤ 3) (by decide +kernel)).2

-- Reciprocal gap 1/2, rate 1/4 and length four: failure has probability at most 1/16.
local instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩
example : ((bad (ZMod 257) 4 1 2).card : ℝ) / Fintype.card (Matrix (Fin 4) (Fin 1) (ZMod 257))
    ≤ 1 / 16 := by
  have h := (reciprocal_gap (ZMod 257) 2 1 (by decide) (by decide) (by rw [ZMod.card]; decide)).1
  simpa only [show (1 / (2 : ℝ) ^ (2 * 2 * 1)) = 1 / 16 by norm_num] using h

end LargeAlphabetDistanceTest
