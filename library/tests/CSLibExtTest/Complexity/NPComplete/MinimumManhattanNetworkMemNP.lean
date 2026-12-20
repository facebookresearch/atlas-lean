/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumManhattanNetworkMemNP

/-! # Tests for the MINIMUM MANHATTAN NETWORK verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork

open MetaMathlibExt.BitstringEncoding (bitEncode)

private def a : Vertex := ((0, 1), (0, 0))
private def b : Vertex := ((0, 0), (0, 0))
private def c : Vertex := ((0, 0), (1, 0))

-- The two terminals can use the same bend and traverse both segments in either direction.
private def bend : Cert := ([(a, b), (b, c)],
  [(a, a), (a, c), (b, c), (c, c), (c, a), (b, a)], [1, 1])

example : passes ([a, c], 2) bend = true := by decide
example : passes ([a, c], 1) bend = false := by decide

-- A diagonal shortcut, a forged charge and a claim with no advancing step all fail.
example : passes ([a, c], 2) ([(a, c)], bend.2.1, [2]) = false := by decide
example : passes ([a, c], 1) (bend.1, bend.2.1, [0, 1]) = false := by decide
example : passes ([a, c], 2) (bend.1, [(a, a), (c, c), (a, c), (c, a)], [1, 1]) = false := by
  decide

-- The same point can have two different encodings. No segment is needed for it.
example : passes ([b, ((1, 1), (2, 2))], 1) ([], [(b, b)], []) = true := by decide
example : passes ([], 0) ([], [], []) = false := by decide

private def emptyInput := bitEncode (([], 1) : MinimumManhattanNetworkInstance)
private def emptyCert := bitEncode (([], [], []) : Cert)

example : verify (emptyInput, emptyCert) = true := by decide
example : verify ([true], emptyCert) = false := by decide
example : verify (emptyInput, [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork
