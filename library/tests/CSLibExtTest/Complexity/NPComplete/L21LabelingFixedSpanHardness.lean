/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.L21LabelingFixedSpanHardness

/-! # Tests for the fixed-span L(2,1)-labeling reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan

open BitstringEncoding

/-- The reduction includes the smallest allowed span. -/
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (l21LabelingFixedSpanDec 4) :=
  satDec_polyManyOneRed_l21LabelingFixedSpan 4 le_rfl

private def unitClause (b : Bool) : Cslib.Logic.LegacyPL.CNFClause := [(0, b), (0, b), (0, b)]

/-- Repeated literals are allowed, including on the long arms at span four. -/
example : l21LabelingFixedSpanDec 4 (bitEncode (reduce 4 (1, [unitClause true]))) = true := by
  simp only [l21LabelingFixedSpanDec, bitDecode_bitEncode, decide_eq_true_eq]
  apply (reduce_iff le_rfl _).mp
  exact ⟨(valid_iff _).mp (by decide), [true], rfl, by simp [unitClause]⟩

/-- At larger spans the extra copies of a literal must still agree with its other uses. -/
example : ¬ L21LabelingFixedSpanFeasible 6
    (target 6 (triples [unitClause true, unitClause false])) := by
  intro h
  obtain ⟨g, hg⟩ := good_of_feasible h
  have hw := (valid_iff (1, [unitClause true, unitClause false])).mp (by decide)
  obtain ⟨l, _, hs⟩ := (split_correct _ hw).mpr (realizable_of_good (by decide) hg)
  have ht := hs (unitClause true) (by simp)
  have hf := hs (unitClause false) (by simp)
  simp [unitClause] at ht hf
  simp [ht] at hf

/-- The first span using short arms also rejects an out-of-range variable. -/
example : reduce 5 (0, [unitClause true]) = reject := by decide

/-- A large declared variable count does not generate any vertices for unused variables. -/
example : reduce 5 (1000000, []) = (1, []) := by decide

end MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan
