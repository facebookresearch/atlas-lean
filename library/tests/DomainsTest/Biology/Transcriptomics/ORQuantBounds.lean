/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Transcriptomics.ORQuantBounds

/-!
# Tests for the OR-Quant oracle program

On two vertices and a single marked arc, the program charges thirteen local steps, within
the bound `3 · 2 + 4 · 1 + 4 = 14`, and makes two queries, whatever the oracle answers. The
deletion query then lists no arc, and the redirection query sends the arc to `none`.
-/

namespace DomainsTest.Biology.ORQuantBounds

open WantedExt.Biology.ORQuantBoundsWanted

private def markedArc : ArcRecord (Fin 2) Unit := ⟨(), 0, 1, 1, true⟩

example (oracle : FlowQuery (Option (Fin 2)) Unit → ℝ) (U : ℝ) :
    (execute oracle (orQuantProgram [0, 1] [markedArc] 0 1 U)).2 = (13, 2) := rfl

example (oracle : FlowQuery (Option (Fin 2)) Unit → ℝ) (U : ℝ) :
    (execute oracle (orQuantProgram [0, 1] [markedArc] 0 1 U)).1 =
      (U - oracle ⟨[some 0, some 1], [], some 0, some 1⟩,
        oracle ⟨[none, some 0, some 1], [⟨(), some 0, none, 1, false⟩], some 0, none⟩) := rfl

end DomainsTest.Biology.ORQuantBounds
