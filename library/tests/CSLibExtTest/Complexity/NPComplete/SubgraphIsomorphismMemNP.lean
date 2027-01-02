/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SubgraphIsomorphismMemNP

namespace MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : subgraphIsomorphismDec ∈ Cslib.Complexity.NP := subgraphIsomorphism_mem_NP

-- No rows are needed for isolated vertices, but their number still matters.
example : verify (bitEncode ((0, [], 0, []) : SubgraphIsomorphismInstance), []) = true := by
  decide

example : verify (bitEncode ((3, [], 4, []) : SubgraphIsomorphismInstance), []) = false := by
  decide

-- The edge is reversed, a host edge is unused, and vertex 2 of the pattern is isolated.
example : verify (bitEncode ((3, [(1, 0), (1, 2)], 3, [(0, 1)]) : SubgraphIsomorphismInstance),
    bitEncode ([(0, 0), (1, 1)] : List (ℕ × ℕ))) = true := by
  decide

-- Both edges are covered, but two distinct pattern vertices have the same image.
example : verify (bitEncode ((3, [(0, 1)], 3, [(0, 1), (0, 2)]) : SubgraphIsomorphismInstance),
    bitEncode ([(0, 0), (1, 1), (2, 1)] : List (ℕ × ℕ))) = false := by
  decide

-- A repeated endpoint in the certificate is harmless if its two rows agree.
example : verify (bitEncode ((3, [(0, 1), (0, 2)], 3, [(0, 1), (0, 2)]) :
    SubgraphIsomorphismInstance), bitEncode ([(0, 0), (0, 0), (1, 1), (2, 2)] :
      List (ℕ × ℕ))) = true := by
  decide

-- Even the empty pattern cannot pass with a malformed host edge list.
example : verify (bitEncode ((2, [(0, 1), (1, 0)], 0, []) : SubgraphIsomorphismInstance), []) =
    false := by decide

example : verify ([true], []) = false := by decide

example : verify (bitEncode ((0, [], 0, []) : SubgraphIsomorphismInstance), [true]) = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism
