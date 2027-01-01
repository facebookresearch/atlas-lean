/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IndependentDominatingSetPlanarBipartiteSubcubicGirthNineHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.DenseToBinary
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for the reduction to INDEPENDENT DOMINATING SET on planar bipartite subcubic graphs of
girth at least 9

The map replaces every edge of a DOMINATING SET instance by a path with three inner vertices.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace IndependentDominatingSetPlanarBipartiteSubcubicGirthNineHardness

open MetaMathlibExt.Complexity.NPComplete IndependentDominatingSetPlanarBipartiteSubcubicGirthNine
open DominatingSet (DominatingSetFeasible)
open IndependentDominatingSet (IndependentDominatingSetFeasible)
open Cslib.Complexity Cslib.Complexity.DenseSAT.ToBinary Cslib.CookLevin

-- An instance without edges stays as it is.
example : subdivide (2, [], 1) = (2, [], 1) := by decide

-- The new vertices are `3`, `4` and `5` on the first edge and `6`, `7` and `8` on the second, and
-- the bound grows by two.
example : subdivide (3, [(0, 1), (2, 1)], 1) =
    (9, [(0, 3), (3, 4), (4, 5), (5, 1), (2, 6), (6, 7), (7, 8), (8, 1)], 3) := by decide

private instance instDecidableRelEdgeGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    DecidableRel (Karp.edgeGraph n es).Adj := fun u v =>
  decidable_of_iff' _ (SimpleGraph.fromRel_adj _ u v)

-- Two adjacent vertices with two leaves each: the two vertices dominate the graph, but no two
-- independent vertices do.
private abbrev doubleStar : DominatingSet.DominatingSetInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)], 2)

private theorem doubleStar_feasible : DominatingSetFeasible doubleStar := by
  unfold DominatingSetFeasible DominatingSet.Graph
  decide +kernel

example : ¬ IndependentDominatingSetFeasible doubleStar := by
  unfold IndependentDominatingSetFeasible IndependentDominatingSet.Graph
  decide +kernel

-- The new instance has an independent dominating set.
example : IndependentDominatingSetFeasible (subdivide doubleStar) :=
  (feasible_subdivide_iff (by unfold DominatingSet.WellFormed; decide)).2 doubleStar_feasible

-- The formula `x₀` is mapped to a yes-instance, and the formula `x₀ ∧ ¬x₀` and the empty bit
-- string, which encodes no formula, are mapped to no-instances.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    independentDominatingSetPlanarBipartiteSubcubicGirthNineDec
      (f (encodeCNF [[(0, true)]])) = true ∧
    independentDominatingSetPlanarBipartiteSubcubicGirthNineDec
      (f (encodeCNF [[(0, true)], [(0, false)]])) = false ∧
    independentDominatingSetPlanarBipartiteSubcubicGirthNineDec (f []) = false := by
  obtain ⟨f, hf, h⟩ :=
    satDec_polyManyOneRed_independentDominatingSetPlanarBipartiteSubcubicGirthNine
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  exact ⟨⟨fun _ => true, by simp⟩, by simp [CNFSat], satDec_of_decodeCNF_eq_none rfl⟩

example : NPHard independentDominatingSetPlanarBipartiteSubcubicGirthNineDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_independentDominatingSetPlanarBipartiteSubcubicGirthNine

end IndependentDominatingSetPlanarBipartiteSubcubicGirthNineHardness
end CSLibExtTest.Complexity.NPComplete
