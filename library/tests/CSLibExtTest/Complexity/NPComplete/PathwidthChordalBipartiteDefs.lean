/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteDefs

/-!
# Exposed definition checks for PATHWIDTH on chordal bipartite graphs

A plain import of `PathwidthChordalBipartiteDefs` (which `PathwidthChordalBipartiteWanted`
re-exports via `public import`) must unfold both `WellFormed` and `pathwidthChordalBipartiteDec`.
-/

namespace CSLibExtTest.Complexity.NPComplete.PathwidthChordalBipartiteDefs

open MetaMathlibExt.BitstringEncoding (bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (Graph PathwidthChordalGraphsFeasible PathwidthChordalGraphsInstance)

-- `pathwidthChordalBipartiteDec` unfolds directly on the empty bitstring.
example : pathwidthChordalBipartiteDec [] = false := rfl

-- `WellFormed` unfolds directly under a plain import.
example (i : PathwidthChordalGraphsInstance) :
    WellFormed i ↔
      (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
        (Graph i).IsBipartite ∧
        (∀ k, 6 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph i)) ∧ 0 < i.2.2 :=
  Iff.rfl

-- A zero bound is rejected by `WellFormed`.
example : ¬ WellFormed (0, [], 0) := fun h => Nat.lt_irrefl 0 h.2.2.2

-- On any encoded instance, `pathwidthChordalBipartiteDec` unfolds to `WellFormed` and feasibility.
example (i : PathwidthChordalGraphsInstance) :
    pathwidthChordalBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  classical
  simp [pathwidthChordalBipartiteDec, bitDecode_bitEncode]

end CSLibExtTest.Complexity.NPComplete.PathwidthChordalBipartiteDefs
