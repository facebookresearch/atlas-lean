/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneHardness
import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-! # SAT reduces to WEIGHTED RADIUS with lengths zero and one: preserved answers and
NP-completeness -/

namespace CSLibExtTest.Complexity.NPComplete.WeightedRadiusZeroOneHardness

open Cslib.Complexity Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.WeightedDiameter (WeightedDiameterInstance)
open MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne

-- The reduction sends the empty formula, satisfied by every assignment, to a yes-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    weightedRadiusZeroOneDec (f (encodeCNF [])) = true := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_weightedRadiusZeroOne
  refine ⟨f, hf, (h _).symm.trans ?_⟩
  simp only [satDec, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
  exact ⟨[], rfl, fun _ => false, by simp⟩

-- It sends the formula with one empty clause, which no assignment satisfies, to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    weightedRadiusZeroOneDec (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_weightedRadiusZeroOne
  refine ⟨f, hf, (h _).symm.trans ?_⟩
  simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
  rintro ⟨φ, he, v, hv⟩
  obtain rfl := encodeCNF_injective he
  simpa using hv [] (by simp)

-- Malformed input: the empty bit string encodes no formula and goes to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    weightedRadiusZeroOneDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_weightedRadiusZeroOne
  refine ⟨f, hf, (h _).symm.trans ?_⟩
  simp only [satDec, ite_eq_right_iff, Bool.true_eq_false, imp_false]
  rintro ⟨φ, he, -⟩
  simp [encodeCNF] at he

-- The one-vertex graph without edges, with bound `1`: its vertex is a centre.
example : weightedRadiusZeroOneDec (bitEncode ((1, [], [], 1) : WeightedDiameterInstance)) =
    true := by
  simp only [weightedRadiusZeroOneDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed, MetaMathlibExt.Complexity.NPComplete.WeightedDiameter.WellFormed],
    [], List.Perm.refl _, 0, fun v => ?_⟩
  obtain rfl : v = 0 := Subsingleton.elim _ _
  exact ⟨.nil, SimpleGraph.Walk.IsPath.nil,
    by simp [MetaMathlibExt.Complexity.NPComplete.WeightedDiameter.weightedLength]⟩

-- The same graph with bound `2` is malformed: the bound must be `1`.
example : weightedRadiusZeroOneDec (bitEncode ((1, [], [], 2) : WeightedDiameterInstance)) =
    false := by
  simp [weightedRadiusZeroOneDec, bitDecode_bitEncode, WellFormed]

-- WEIGHTED RADIUS with lengths `0` and `1` and bound `1` is NP-hard, and with its membership
-- in NP, NP-complete.
example : NPHard weightedRadiusZeroOneDec :=
  NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_weightedRadiusZeroOne

example : NPComplete weightedRadiusZeroOneDec :=
  NPComplete.mk weightedRadiusZeroOne_mem_NP
    (NPHard.of_polyManyOneRed Cslib.Complexity.CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_weightedRadiusZeroOne)

end CSLibExtTest.Complexity.NPComplete.WeightedRadiusZeroOneHardness
