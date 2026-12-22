/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnectedMemNP

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected

open MetaMathlibExt.BitstringEncoding (bitEncode)
open PartitionIntoCliques (PartitionIntoCliquesInstance)

example : partitionIntoCliquesLocallyConnectedDec ∈ Cslib.Complexity.NP :=
  partitionIntoCliquesLocallyConnected_mem_NP

-- A single edge is one clique, and both neighbourhoods are singletons.
example : verify (bitEncode ((2, [(0, 1)], 1) : PartitionIntoCliquesInstance),
    pack (bitEncode ([(0, 1)] : List (ℕ × ℕ)))
      (frames (List.ofFn (row (n := 2) (fun _ => 0) (fun _ _ => 0))))) = true := by
  decide

-- An isolated vertex admits a clique label but has no possible neighbourhood root.
example : verify (bitEncode ((1, [], 1) : PartitionIntoCliquesInstance),
    pack [] (frames (List.ofFn (row (n := 1) (fun _ => 0) (fun _ _ => 0))))) = false := by
  decide

-- A duplicate index cannot stand in for a missing vertex.
example : numbered (bitEncode (2 : ℕ)) (frames [pack [] [], pack [] []]) = false := by
  decide

-- Even with singleton neighbourhoods, two disjoint edges cannot share a single clique.
example : tableTest (bitEncode ([(0, 1), (2, 3)] : List (ℕ × ℕ))) (bitEncode (1 : ℕ))
    (frames (List.ofFn (row (n := 4) (fun _ => 0) (fun _ _ => 0)))) = false := by
  decide

-- An undecodable instance cannot pass.
example : verify ([], []) = false := by decide

-- In a triangle every neighbourhood is an edge. Equal ranks do not certify its connectivity.
example : tableTest (bitEncode ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ))) (bitEncode (1 : ℕ))
    (frames (List.ofFn (row (n := 3) (fun _ => 0) (fun _ _ => 0)))) = false := by
  decide

-- Strictly increasing ranks work in the same graph, regardless of edge orientation.
example : tableTest (bitEncode ([(0, 1), (1, 2), (2, 0)] : List (ℕ × ℕ))) (bitEncode (1 : ℕ))
    (frames (List.ofFn (row (n := 3) (fun _ => 0) (fun _ u => u.val)))) = true := by
  decide

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesLocallyConnected
