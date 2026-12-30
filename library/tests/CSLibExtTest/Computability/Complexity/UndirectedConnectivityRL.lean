/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.USTCON.FlatCoins
import CSLibExt.Computability.Complexity.UndirectedConnectivityRL
import CSLibExtTest.Computability.Complexity.USTCON.WalkMachine
meta import CSLibExt.Computability.Complexity.USTCON.InputWalk

/-! # Tests for the USTCON edge-list walk

Examples exercise unused ports, ignored invalid edges, reversed edges, noncanonical equal labels
and a sparse 129-bit label. A small path checks the accepting word count, and a type check uses
the unconditional randomized log-space theorem at its public interface.
-/

namespace Cslib.Complexity.USTCON.Tests

open MetaMathlibExt.BitstringEncoding

private def encode (n : ℕ) (E : List (ℕ × ℕ)) (s t : ℕ) : List Bool := bitEncode (n, E, s, t)

-- Follow the first edge backwards, ignore an invalid edge, and follow the third edge forwards.
private def chain : List Bool := encode 3 [(1, 0), (1, 9), (1, 2)] 0 2

example : nextSlot chain .source 0 = .endpoint 0 false := by decide
example : nextSlot chain (.endpoint 0 false) 1 = .endpoint 0 false := by decide
example : nextSlot chain (.endpoint 0 false) 2 = .endpoint 2 true := by decide
example : nextSlot chain .source 10 = .source := by decide

-- A zero-step walk counts the initial visit even when the two numerals are noncanonical
-- and have different bit lengths. Here $n=3$ and both distinguished labels decode to $2$.
private def aliasInput : List Bool :=
  delimit (bitEncode (3 : ℕ)) ++ delimit [] ++ delimit [false] ++ [false, true]

example : slotHits aliasInput .source 0 Fin.elim0 = true := by decide
example : slotHits chain .source 0 Fin.elim0 = false := by decide

-- No walk can rescue a parse failure, even with an arbitrary coin string.
example (r : Fin (walkHorizon 0 * (0 : ℕ).size) → Bool) : runWalk [] r = false :=
  runWalk_reject [] rfl r

-- Of the four two-step, one-bit port words for the three-vertex path, only the
-- word that takes the first edge and then the second edge reaches the far end.
example : (Finset.univ.filter fun r : Fin 2 → Fin 1 → Bool =>
    walkHits (stepEdge 3 [(0, 1), (1, 2)] 1) 2 0 2 r).card = 1 := by decide

-- Vertex 5 is not available as an intermediate vertex, even though both edges list it.
private def broken : List Bool := encode 2 [(0, 5), (5, 1)] 0 1

example : nextSlot broken .source 0 = .source := by decide
example : nextSlot broken .source 1 = .source := by decide

-- A 129-bit vertex label with only one listed edge.
private def sparseInput : List Bool := encode (2^129) [(2^128, 1)] 1 (2^128)

#guard nextSlot sparseInput .source 0 == .endpoint 0 false

-- Check the public, unconditional membership theorem at its original interface.
example : MetaMathlibExt.Complexity.KeyTheorems.USTCONInL.ustconDec ∈
    Cslib.Complexity.Classes.RL := Cslib.Complexity.Classes.ustcon_mem_rl

end Cslib.Complexity.USTCON.Tests
