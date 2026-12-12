/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SimpleGraph.CycleCover

@[expose] public section

namespace MathlibExt.Geometry.NonbacktrackingClosedWalkWanted

/-- A closed walk of positive length in a finite simple graph that never reverses an edge
at an interior step contains a cycle using only edges traversed by the walk. The
nonbacktracking condition does not compare the last edge with the first edge.

Source: G. Evans, *MA32410: Graphs and Networks*, Aberystwyth University, 2025–26,
Definition 3.16 and Theorem 3.17(2), with its proof:
https://users.aber.ac.uk/dfe/MA32410/notes/MA32410_module_notes_2025-26.pdf. -/
theorem_wanted exists_cycle_edges_subset_of_nonbacktracking
    {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} (w : G.Walk v v)
    (hpos : 0 < w.length)
    (hnb : ∀ i : ℕ, 1 ≤ i → i < w.length →
      w.getVert (i - 1) ≠ w.getVert (i + 1)) :
    ∃ c : SimpleGraph.Cycle G, c.edges ⊆ w.edges

end MathlibExt.Geometry.NonbacktrackingClosedWalkWanted
