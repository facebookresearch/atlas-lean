/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsMemNP

/-!
# Certificate tests for MAXIMUM LENGTH-BOUNDED DISJOINT PATHS
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths

open BitstringEncoding

example : maximumLengthBoundedDisjointPathsDec ∈ Cslib.Complexity.NP :=
  maximumLengthBoundedDisjointPaths_mem_NP

-- Two paths through the middle vertices `1` and `2`, and the edge `{0, 3}`.
private def edges : List (ℕ × ℕ) := [(0, 1), (1, 3), (0, 2), (2, 3), (0, 3)]

private def input (J K : ℕ) := bitEncode (4, edges, 0, 3, J, K)

/-- Decode the instance and certificate as a pair, rejecting a failed decode and otherwise
running the typed check. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (delimit q.1 ++ q.2)).elim false check

-- Three paths with at most two edges each, the direct edge listed first.
example : verify (input 3 2, bitEncode ([[], [1], [2]] : List (List ℕ))) = true := by
  decide +kernel

-- With one edge per path allowed, only the direct edge remains.
example : verify (input 3 1, bitEncode ([[], [1], [2]] : List (List ℕ))) = false := by
  decide +kernel

example : verify (input 1 1, bitEncode ([[]] : List (List ℕ))) = true := by
  decide +kernel

-- The same path twice, along the direct edge, does not give two different paths.
example : verify (input 2 2, bitEncode ([[], []] : List (List ℕ))) = false := by
  decide +kernel

-- Two paths through the same middle vertex are not disjoint.
example : verify (input 2 3, bitEncode ([[1], [2, 0, 1]] : List (List ℕ))) = false := by
  decide +kernel

-- `{1, 2}` is not an edge.
example : verify (input 1 3, bitEncode ([[1, 2]] : List (List ℕ))) = false := by
  decide +kernel

-- The number of rows must be `J`.
example : verify (input 3 2, bitEncode ([[], [1]] : List (List ℕ))) = false := by
  decide +kernel

-- A reversed duplicate edge makes the instance malformed.
example : verify (bitEncode (4, edges ++ [(3, 0)], 0, 3, 1, 1),
    bitEncode ([[]] : List (List ℕ))) = false := by
  decide +kernel

example : verify ([], bitEncode ([[]] : List (List ℕ))) = false := by
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
