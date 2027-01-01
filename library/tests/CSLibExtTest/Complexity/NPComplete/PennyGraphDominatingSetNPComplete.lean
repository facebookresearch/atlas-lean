/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PennyGraphDominatingSetNPComplete
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the penny graph language and its NP-completeness theorem. -/

namespace MetaMathlibExt.Complexity.NPComplete.PennyGraphDominatingSet

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode)
open MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet

example : pennyGraphDominatingSetDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.NP →
        Cslib.CookLevin.PolyManyOneRed L pennyGraphDominatingSetDec :=
  pennyGraphDominatingSet_npComplete

private def origin : RatCode × RatCode := (((0, 0), 1), ((0, 0), 1))

-- The one-point instance accepts at budget one, but not at budget zero.
example : pennyGraphDominatingSetDec (bitEncode (([origin], 1) : UnitDiskDominatingSetInstance)) =
    true := by
  simp only [pennyGraphDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_, by decide, by decide⟩, ?_⟩, Finset.univ, by simp, fun i => .inl ?_⟩
  · simp [origin]
  · simp
  · intro i j h
    fin_cases i
    fin_cases j
    exact (h rfl).elim
  · exact Finset.mem_univ _

example : pennyGraphDominatingSetDec (bitEncode (([origin], 0) : UnitDiskDominatingSetInstance)) =
    false := by
  simp [pennyGraphDominatingSetDec, WellFormed, UnitDiskDominatingSet.WellFormed]

-- Two points at distance less than one violate well-formedness even with budget two.
example : ¬ WellFormed ([origin, (((1, 0), 2), origin.2)], 2) := by
  intro h
  have hd := h.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  rw [← sq_le_sq₀ zero_le_one dist_nonneg, EuclideanSpace.dist_sq_eq] at hd
  norm_num [Fin.sum_univ_two, PlanarKMeans.point, origin, RatCode.val, Real.dist_eq] at hd

end MetaMathlibExt.Complexity.NPComplete.PennyGraphDominatingSet
