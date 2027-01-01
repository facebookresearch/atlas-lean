/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.StrongEdgeColoring
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the SAT reduction to strong edge coloring -/

namespace MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring

open Cslib.CookLevin Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed satDec strongEdgeColoringDec :=
  satDec_polyManyOneRed_strongEdgeColoring

-- The two wires conflict via the original edge. Its own color can be shared with a spare spoke.
example : augment 2 [(1, 0)] =
    (7, [(1, 0), (0, 2), (1, 3), (6, 2), (6, 3), (6, 4), (6, 5)], 7) := rfl

example : Near (edges 2 [(1, 0)]) (wire 2 0) (wire 2 1) ∧
    ¬ Near (edges 2 [(1, 0)]) (1, 0) (spoke 2 2) := by
  simp [Near, edges, wire, spoke, List.range_succ]

-- An empty graph has no wires or spokes, only the new center.
example : augment 0 [] = (1, [], 3) := rfl

-- Check the actual composition even on strings the CNF parser rejects.
example (x : List Bool) (hx : decodeCNF x = none) :
    strongEdgeColoringDec (reduce (reduceCol x)) = false := by
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [he, ← reduce_correct hb, ← he, ← satDec_eq_col3Dec_reduceCol]
  exact Cslib.Complexity.DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none hx

end MetaMathlibExt.Complexity.NPComplete.StrongEdgeColoring
