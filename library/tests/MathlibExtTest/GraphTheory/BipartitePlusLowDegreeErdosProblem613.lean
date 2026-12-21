/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! # Regression tests for Pikhurko's 16-vertex witness -/

namespace MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613Wanted

open Finset SimpleGraph

-- Hand count: 15 at the hub; 2 · 7 and 5 · 3 on the left; 3 · 8 and 5 · 4 on the right.
-- Use the degree sum rather than the production proof's edge enumeration.
example : pikhurko613Graph.edgeFinset.card = 44 := by
  have h := pikhurko613Graph.sum_degrees_eq_twice_card_edges
  have hdegrees : ∑ v : Fin 16, pikhurko613Graph.degree v = 88 := by
    simp_rw [← card_neighborFinset_eq_degree, pikhurko613Graph_neighborFinset]
    decide +kernel
  omega

-- An independent vertex is joined to its clique, not to another independent vertex or
-- the other block.
example : pikhurko613Graph.neighborFinset (3 : Fin 16) = {0, 1, 2} := by
  rw [pikhurko613Graph_neighborFinset]
  decide

-- The hub sees exactly five neighbours of its own colour in this colouring.
example : ((pikhurko613Graph.neighborFinset 0).filter (fun v => v.val ≤ 5)).card = 5 := by
  rw [pikhurko613Graph_neighborFinset]
  decide

-- With the hub alone in its colour, vertex 8 sees the seven other vertices of its block.
example : ((pikhurko613Graph.neighborFinset 8).filter (fun v => v ≠ 0)).card = 7 := by
  rw [pikhurko613Graph_neighborFinset]
  decide

example : ¬ bipartitePlusLowDegreeDecomposition :=
  bipartitePlusLowDegreeDecomposition_refuted

end MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613Wanted
