/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.JigsawPuzzleHardness

/-! Tests for `JigsawPuzzleHardness`:
1. Type check of `satDec_polyManyOneRed_jigsawPuzzle`.
2. Polynomial-time reduction existence and decision agreement on arbitrary inputs.
3. Degenerate inputs (`[]`, `[true]`, `[false]`) preserve the SAT decision. -/

namespace MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle

-- 1. Direct type check of the polynomial-time many-one reduction from SAT to JIGSAW PUZZLE.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec jigsawPuzzleDec :=
  satDec_polyManyOneRed_jigsawPuzzle

-- 2. The reduction yields a polynomial-time computable function agreeing on every input bitstring.
example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x : List Bool, Cslib.CookLevin.satDec x = jigsawPuzzleDec (f x) :=
  satDec_polyManyOneRed_jigsawPuzzle

-- 3. Degenerate inputs (`[]`, `[true]`, `[false]`) preserve the decision under the reduction.
example : ∃ f : List Bool → List Bool,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    Cslib.CookLevin.satDec [] = jigsawPuzzleDec (f []) ∧
    Cslib.CookLevin.satDec [true] = jigsawPuzzleDec (f [true]) ∧
    Cslib.CookLevin.satDec [false] = jigsawPuzzleDec (f [false]) := by
  obtain ⟨f, hf, hred⟩ := satDec_polyManyOneRed_jigsawPuzzle
  exact ⟨f, hf, hred [], hred [true], hred [false]⟩

end MetaMathlibExt.Complexity.NPComplete.JigsawPuzzle
