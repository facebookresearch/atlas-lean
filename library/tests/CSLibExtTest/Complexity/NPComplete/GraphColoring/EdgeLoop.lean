/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.GraphColoring.EdgeLoop

/-!
# Tests for the shared edge-loop skeleton

Checks the edge loop as a function on a small edge list (counter threading and output order), its
failure on an input that ends inside an edge, the output of `convF` on a unary graph encoding, the
two number formats, and the boundary configuration of the stacks.
-/

namespace CSLibExtTest.Complexity.NPComplete.GraphColoring.EdgeLoop

open MetaMathlibExt.Complexity.NPComplete.GraphColoring.EdgeLoop
open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding

/-- A toy per-edge map: count the edges and record whether the endpoints are equal. -/
def toyStep (c u v : ℕ) : ℕ × List Bool := (c + 1, [decide (u = v)])

/-- The counter is threaded through the edges, and their outputs appear in input order. -/
example : allSteps toyStep 0 [(1, 1), (2, 0)] = (2, [true, false]) := rfl

/-- On the unary encoding of an edge list, the loop function agrees with `allSteps`. -/
example : edgesF toyStep 0 (edgeBits [(1, 1), (2, 0)]) = some (2, [true, false]) := by
  rw [edgesF_edgeBits]; rfl

/-- An input that ends inside an edge (one endpoint, no terminator) is rejected. -/
example : edgesF toyStep 0 [true] = none :=
  edgesF_none₁ toyStep (by simp) rfl

/-- `convF` writes the count block, the framed edge output, then the closing number. -/
example : convF toyStep (fun c => delimit (Computability.encodeNat c)) 5
    (encodeE 3 [(0, 0), (1, 2)]) =
      delimit (Computability.encodeNat 5) ++ delimit [true, false] ++
        Computability.encodeNat 5 := by
  rw [convF_encodeE]; rfl

/-- Framed and raw number formats. -/
example : numBits true 2 = delimit (Computability.encodeNat 2) := rfl
example : numBits false 2 = Computability.encodeNat 2 := rfl

/-- Between edges the copy buffer and the gadget registers are empty. -/
example : cfg (E := Bool) [true] 1 0 0 [] [] [] [] (.own .tmp) = [] := rfl
example : cfg (E := Bool) [true] 1 0 0 [] [] [] [] (.own (.ex false)) = [] := rfl
example : cfg (E := Bool) [true] 1 0 0 [] [] [] [] (.own .cnt) = [true] := rfl

end CSLibExtTest.Complexity.NPComplete.GraphColoring.EdgeLoop
