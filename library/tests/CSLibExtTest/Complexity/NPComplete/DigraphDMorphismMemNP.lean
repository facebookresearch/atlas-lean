/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DigraphDMorphismMemNP

/-!
# Digraph D-morphism certificate tests

Exercise the verifier on encoded instances, including the fallback for isolated vertices
and the distinction between sending arcs in either direction and lifting outgoing arcs.
-/

namespace CSLibExtTest.Complexity.NPComplete.DigraphDMorphismMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DigraphDMorphism

example : digraphDMorphismDec ∈ Cslib.Complexity.NP := digraphDMorphism_mem_NP

private def run (i : DigraphDMorphismInstance) (d : ℕ) (T : List (ℕ × ℕ)) : Bool :=
  verify (bitEncode i, bitEncode (d, T))

-- The empty map needs no fallback, even when the target is empty.
example : run (0, [], 0, []) 0 [] = true := by decide
example : run (1, [], 0, []) 0 [] = false := by decide

-- The reverse arc is allowed, the repeat is harmless, and every unlisted vertex maps to 1.
private abbrev sparse : DigraphDMorphismInstance :=
  (1024, [(0, 1), (1, 0), (0, 1)], 2, [(0, 1)])

example : run sparse 1 [(0, 0), (1, 1)] = true := by decide
example : run sparse 0 [(0, 0), (1, 1)] = false := by decide

-- A duplicate key cannot be used to pretend that the table covers the whole graph.
example : run (2, [], 2, [(0, 1)]) 0 [(0, 1), (0, 1)] = false := by decide

-- The source arc maps to the reverse of a target arc, but 0 cannot lift that target arc.
example : run (2, [(1, 0)], 2, [(0, 1)]) 0 [(0, 0), (1, 1)] = false := by decide

-- Loops and undecodable inputs are rejected.
example : run (1, [(0, 0)], 1, [(0, 0)]) 0 [(0, 0)] = false := by decide
example : verify ([], []) = false := by decide

end CSLibExtTest.Complexity.NPComplete.DigraphDMorphismMemNP
