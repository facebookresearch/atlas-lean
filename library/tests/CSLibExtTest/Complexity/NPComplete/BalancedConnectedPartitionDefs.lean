/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BalancedConnectedPartitionDefs

/-!
# BALANCED CONNECTED PARTITION definitions tests

The decision problem accepts exactly the encodings of well-formed feasible instances. Weights are
read from the weight list, with a missing weight read as `0`. An instance whose graph is not
connected and an instance with the bound `0` are malformed, and a single vertex has no partition
into two nonempty sets.
-/

namespace CSLibExtTest.Complexity.NPComplete.BalancedConnectedPartitionDefs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition

-- The decision problem accepts exactly the encodings of well-formed feasible instances.
example (i : BalancedConnectedPartitionInstance) :
    balancedConnectedPartitionDec (bitEncode i) = true ↔
      WellFormed i ∧ BalancedConnectedPartitionFeasible i := by
  simp [balancedConnectedPartitionDec, bitDecode_bitEncode]

-- The weight of a vertex is its entry in the weight list.
example : weight (2, [(0, 1)], [4, 7], 1) 1 = 7 := by decide

-- A missing weight reads as `0`.
example : weight (2, [(0, 1)], [4], 1) 1 = 0 := by decide

-- Two vertices and no edge: the graph is not connected, so the instance is malformed.
example : ¬ WellFormed (2, [], [1, 1], 1) := by
  rintro ⟨-, hconn, -⟩
  have hbot : Graph ((2, [], [1, 1], 1) : BalancedConnectedPartitionInstance) = ⊥ := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h := hconn.preconnected 0 1
  rw [hbot, SimpleGraph.reachable_bot] at h
  exact absurd h (by decide)

-- The bound `0` makes the instance malformed.
example : ¬ WellFormed (2, [(0, 1)], [1, 1], 0) := fun h => absurd h.2.2.2 (by decide)

-- A single vertex has no partition into two nonempty sets.
example : ¬ BalancedConnectedPartitionFeasible (1, [], [5], 1) := by
  rintro ⟨S, hS, hSc, -⟩
  have h : ∀ S : Finset (Fin 1), S.Nonempty → Sᶜ.Nonempty → False := by decide
  exact h S hS hSc

end CSLibExtTest.Complexity.NPComplete.BalancedConnectedPartitionDefs
