/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases for the planar bipartite feedback vertex set reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanar

open MetaMathlibExt.BitstringEncoding

-- The empty formula produces the empty graph. An undecodable graph is rejected.
example : emit [] = (0, [], 0) := rfl
example : feedbackVertexSetBipartitePlanarDec [] = false := rfl

-- A negative unit clause can start the horizontal signal in its last column.
example : feedbackVertexSetBipartitePlanarDec (bitEncode (grid 2 [false, true])) = true := by
  apply (grid_correct (by decide) (by decide)).mpr
  refine ⟨fun i => decide (i = 1), ?_, ?_⟩
  · intro i hi _
    exact .inl (by simp [show i ≠ 1 by omega])
  · intro r hr
    change r * 2 < 2 at hr
    obtain rfl : r = 0 := by omega
    exact ⟨1, by decide, rfl, rfl⟩

-- The same variable cannot satisfy opposite unit clauses in successive rows.
example : feedbackVertexSetBipartitePlanarDec
    (bitEncode (grid 2 [true, false, false, true])) = false := by
  rw [Bool.eq_false_iff, ne_eq, grid_correct (by decide) (by decide)]
  rintro ⟨f, excl, rows⟩
  obtain ⟨i, hi, hx, he⟩ := rows 0 (by decide)
  obtain ⟨j, hj, hy, he'⟩ := rows 1 (by decide)
  have h : i = 0 := by
    by_contra hi'
    have : i = 1 := by omega
    subst i
    contradiction
  have h' : j = 1 := by
    by_contra hj'
    have : j = 0 := by omega
    subst j
    contradiction
  subst i j
  simpa [hx, hy] using excl 0 (by decide) rfl

-- The reduction is total, including malformed SAT encodings.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    feedbackVertexSetBipartitePlanarDec (f [true, true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_feedbackVertexSetBipartitePlanar
  refine ⟨f, hf, ?_⟩
  have bad : [true, true] ∉ Cslib.CookLevin.SATLang := by
    rintro ⟨p, hp, _⟩
    have h := (Cslib.CookLevin.decodeCNF_eq_some_iff _ p).mpr hp.symm
    change none = some p at h
    contradiction
  rw [← he, Cslib.CookLevin.satDec, ite_eq_right bad]

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanar

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar

open BitstringEncoding FeedbackVertexSetBipartitePlanar
open FeedbackVertexSet (FeedbackVertexSetInstance)

-- The empty grid is replaced by a yes-instance at the upper budget boundary.
example : positiveBudget (emit []) = (1, [], 1) := rfl

example :
    feedbackVertexSetPlanarDec (bitEncode ((1, [], 1) : FeedbackVertexSetInstance)) = true := by
  change feedbackVertexSetPlanarDec (bitEncode (positiveBudget (grid 2 []))) = true
  rw [← positiveBudget_grid (by decide) (by decide), grid_correct (by decide) (by decide)]
  exact ⟨fun _ => false, by simp⟩

-- A nonempty grid passes through without changing its edges or budget.
example : positiveBudget (grid 2 [false, true]) = grid 2 [false, true] := rfl

-- Unlike an empty formula, an undecodable SAT input must map to a no-instance.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.decodeCNF x = none → feedbackVertexSetPlanarDec (f x) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_feedbackVertexSetPlanar
  exact ⟨f, hf, fun x hx =>
    (he x).symm.trans (Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx)⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanar
