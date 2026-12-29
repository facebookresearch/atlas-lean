/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CommonEmbeddedSubtreeMemNP

/-!
# Checks for COMMON EMBEDDED SUBTREE

A tree is a list of `(parent code, label)` pairs, code `0` for the root and `k + 1` for parent `k`.
A certificate gives, for `T₁` and for `T₂`, the list of each node followed by its proper ancestors
from the parent up, and the root; then the nodes of the common tree as
`(parent code, image in T₁, image in T₂)`, with its own lists and root. Every check runs the
verifier on the encodings of an instance and a certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree

open BitstringEncoding

example : commonEmbeddedSubtreeDec ∈ Cslib.Complexity.NP := commonEmbeddedSubtree_mem_NP

/-- The verifier on the encodings of an instance and a certificate. -/
private abbrev run (i : Inst) (c : Cert) : Bool := verifier (bitEncode i, bitEncode c)

set_option maxRecDepth 8000

-- Two one-node trees with the same label share their node; with different labels they share
-- nothing.
example : run ([(0, 5)], [(0, 5)], 1) (([[0]], 0), ([[0]], 0), [(0, 0, 0)], ([[0]], 0)) = true := by
  decide
example :
    run ([(0, 5)], [(0, 6)], 1) (([[0]], 0), ([[0]], 0), [(0, 0, 0)], ([[0]], 0)) = false := by
  decide

-- The chain `1 → 2` embeds into the chain `1 → 9 → 2` by skipping the middle node: an embedding
-- keeps ancestors, not parents. Asking for three common nodes fails.
example : run ([(0, 1), (1, 2)], [(0, 1), (1, 9), (2, 2)], 2)
    (([[0], [1, 0]], 0), ([[0], [1, 0], [2, 1, 0]], 0), [(0, 0, 0), (1, 1, 2)],
      ([[0], [1, 0]], 0)) = true := by
  decide
example : run ([(0, 1), (1, 2)], [(0, 1), (1, 9), (2, 2)], 3)
    (([[0], [1, 0]], 0), ([[0], [1, 0], [2, 1, 0]], 0), [(0, 0, 0), (1, 1, 2)],
      ([[0], [1, 0]], 0)) = false := by
  decide

-- Every node of the common tree is mapped to a node with its label, but the two nodes of the chain
-- `1 → 1` go to two siblings of `T₂`, which are not ancestor and descendant: rejected.
example : run ([(0, 1), (1, 1)], [(0, 7), (1, 1), (1, 1)], 2)
    (([[0], [1, 0]], 0), ([[0], [1, 0], [2, 0]], 0), [(0, 0, 1), (1, 1, 2)],
      ([[0], [1, 0]], 0)) = false := by
  decide

-- Both nodes of the common tree go to the same node of `T₁`: rejected.
example : run ([(0, 1), (1, 1)], [(0, 1), (1, 1)], 2)
    (([[0], [1, 0]], 0), ([[0], [1, 0]], 0), [(0, 1, 0), (1, 1, 1)], ([[0], [1, 0]], 0)) =
      false := by
  decide

-- A list that skips the parent, a list that does not start with its own node, and a root that is
-- not one: rejected.
example : run ([(0, 1), (1, 2), (2, 3)], [(0, 1)], 1)
    (([[0], [1, 0], [2, 0]], 0), ([[0]], 0), [(0, 0, 0)], ([[0]], 0)) = false := by
  decide
example : run ([(0, 1), (1, 2)], [(0, 1)], 1)
    (([[0], [0]], 0), ([[0]], 0), [(0, 0, 0)], ([[0]], 0)) = false := by
  decide
example : run ([(0, 1), (1, 2)], [(0, 1)], 1)
    (([[0], [1, 0]], 1), ([[0]], 0), [(0, 0, 0)], ([[0]], 0)) = false := by
  decide

-- Malformed instances: two roots, a cycle, and `K = 0`.
example : run ([(0, 1), (0, 1)], [(0, 1)], 1)
    (([[0], [1]], 0), ([[0]], 0), [(0, 0, 0)], ([[0]], 0)) = false := by
  decide
example : run ([(2, 1), (1, 1)], [(0, 1)], 1)
    (([[0, 1], [1, 0]], 0), ([[0]], 0), [(0, 0, 0)], ([[0]], 0)) = false := by
  decide
example :
    run ([(0, 5)], [(0, 5)], 0) (([[0]], 0), ([[0]], 0), [(0, 0, 0)], ([[0]], 0)) = false := by
  decide

-- Undecodable inputs are rejected.
example : verifier (bitEncode (([(0, 5)], [(0, 5)], 1) : Inst), [true, true, true]) = false := by
  decide
example : verifier ([], []) = false := by
  decide

end MetaMathlibExt.Complexity.NPComplete.CommonEmbeddedSubtree
