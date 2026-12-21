/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.AffineRootSplitting
import Mathlib.Algebra.Field.ZMod

open Finset Polynomial Polynomial.AffineRootSplitting

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5
private noncomputable def p : F[X] := X * (X - 1)

-- Twelve of the twenty affine transformations split the two roots.
example : (univ.filter fun ab : Fˣ × F ↦
    ((splitFactor p ab.1 ab.2 2).eval ab.2 = 0 ↔
      (splitFactor p ab.1 ab.2 2).eval ((ab.1 : F) + ab.2) ≠ 0)).card = 12 := by
  have h := card_separating_affine_changes (F := F) (h := 2) (by norm_num [ZMod.card])
    (x := 0) (y := 1) (g := p) (by simp [p, IsRoot.def]) (by simp [p, IsRoot.def]) zero_ne_one
  simpa using h

-- Identity sends 0 outside the two nonzero squares and 1 inside; translating by 2
-- sends the roots to the two nonsquares, so not every transformation works.
example : (splitFactor p 1 0 2).IsRoot 1 ∧ ¬ (splitFactor p 1 0 2).IsRoot 0 ∧
    ¬ (splitFactor p 1 2 2).IsRoot 2 ∧ ¬ (splitFactor p 1 2 2).IsRoot 3 := by
  simp only [splitFactor, isRoot_gcd_iff_isRoot_left_right]
  simp [IsRoot.def, p]
  decide
