/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MonopolarityTriangleFreeMemNP

/-!
# Tests for MONOPOLARITY OF TRIANGLE-FREE GRAPHS membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.MonopolarityTriangleFreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete MonopolarityTriangleFree

-- The path `0 - 1 - 2 - 3`: the edge `{1, 2}` is a clique and `{0, 3}` is stable. The colouring
-- part gives every endpoint its own colour.
example : check (4, [(0, 1), (1, 2), (2, 3)])
    ([(0, 1), (1, 2), (2, 3)], [1, 2]) = true := by
  decide

-- With this certificate, the encoding of the path is a yes-instance.
example : monopolarityTriangleFreeDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3)]) : MonopolarityTriangleFreeInstance)) = true := by
  simp only [monopolarityTriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact sound (c := ([(0, 1), (1, 2), (2, 3)], [1, 2])) (by decide)

-- An edge with no endpoint in `S` joins two vertices of the stable set.
example : check (4, [(0, 1), (1, 2), (2, 3)])
    ([(0, 1), (1, 2), (2, 3)], [1]) = false := by
  decide

-- Three vertices `0 - 1 - 2` of `S` along a path do not induce a union of cliques.
example : check (4, [(0, 1), (1, 2), (2, 3)])
    ([(0, 1), (1, 2), (2, 3)], [0, 1, 2]) = false := by
  decide

-- A triangle is rejected whatever the certificate.
example : check (3, [(0, 1), (1, 2), (0, 2)]) ([(0, 1), (1, 2), (0, 2)], [0, 1]) = false := by
  decide

-- A malformed edge list (a loop) fails the colouring part.
example : check (2, [(0, 0)]) ([(0, 0)], [0]) = false := by
  decide

-- A graph without edges is monopolar with an empty `S`, even with many vertices.
example : check (2 ^ 20, []) ([], []) = true := by
  decide

-- An undecodable bit string is a no-instance.
example : monopolarityTriangleFreeDec [] = false := rfl

end CSLibExtTest.Complexity.NPComplete.MonopolarityTriangleFreeMemNP
