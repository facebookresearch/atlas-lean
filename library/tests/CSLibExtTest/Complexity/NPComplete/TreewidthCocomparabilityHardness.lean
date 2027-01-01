/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityHardness
import CSLibExt.Complexity.NPComplete.TreewidthCoBipartiteDefs
import CSLibExt.Complexity.NPComplete.TreewidthCocomparabilityMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the reduction of SAT to TREEWIDTH OF COCOMPARABILITY GRAPHS
-/

open SimpleGraph

namespace CSLibExtTest.Complexity.NPComplete.TreewidthCocomparabilityHardness

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ComparabilityGraphSandwich
open MetaMathlibExt.Complexity.NPComplete.Treewidth
open MetaMathlibExt.Complexity.NPComplete.TreewidthCoBipartite
open MetaMathlibExt.Complexity.NPComplete.TreewidthCocomparability
open Cslib.Complexity

-- The two halves of NP-completeness are about the same language.
example : NPComplete treewidthCocomparabilityDec :=
  ⟨treewidthCocomparability_mem_NP, NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_treewidthCocomparability⟩

-- The empty string, where the reduction sends the rejected inputs, is not an instance.
example : treewidthCocomparabilityDec [] = false := rfl

-- An edge joins its ends in both directions, and no vertex is apart from itself.
example : apart (3, [(1, 0)], 0) 0 1 = false ∧ apart (3, [(1, 0)], 0) 1 0 = false := by decide
example : apart (3, [(1, 0)], 0) 1 2 = true ∧ apart (3, [(1, 0)], 0) 2 2 = false := by decide

-- Two disjoint edges have no three pairwise non-adjacent vertices.
example : triples (4, [(0, 1), (2, 3)], 1) = [] := by decide

-- Three vertices without edges. The graph is a cocomparability graph, but it is not co-bipartite.
example : CocomparabilityWellFormed (3, [], 0) :=
  ⟨by simp [WellFormed], fun u v => u < v, inferInstance, fun u v => by
    rw [compl_adj_iff]
    decide +revert⟩

example : ¬CoBipartiteWellFormed (3, [], 0) := fun h =>
  absurd (triples_eq_nil_iff.mpr (isBipartite_iff.mp h.2).2) (by decide)

-- With ten vertices and no edges, the test uses three vertices and finds their triple in all orders.
example : vertices (10, [], 0) = [0, 1, 2] ∧ (triples (10, [], 0)).length = 6 := by decide

-- The complement of a cycle on five vertices is a cycle on five vertices. It has no triangle and is
-- not bipartite, so it is not a comparability graph.
example : ¬CocomparabilityWellFormed (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 2) := fun h => by
  have hf := triples_eq_nil_iff.mp
    (show triples (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 2) = [] by decide)
  obtain ⟨c⟩ := isBipartite_iff.mpr ⟨h.2, hf⟩
  have hne (u v : Fin 5)
      (huv : apart (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 2) u v = true) : c u ≠ c v :=
    c.valid (compl_adj_iff.mpr huv)
  have h₀ := hne 0 2 (by decide)
  have h₁ := hne 2 4 (by decide)
  have h₂ := hne 4 1 (by decide)
  have h₃ := hne 1 3 (by decide)
  have h₄ := hne 3 0 (by decide)
  omega

end CSLibExtTest.Complexity.NPComplete.TreewidthCocomparabilityHardness
