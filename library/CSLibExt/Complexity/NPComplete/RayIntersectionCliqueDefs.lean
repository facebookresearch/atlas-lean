/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

/-!
# CLIQUE in ray intersection graphs: the integer encoding

This is the integer encoding that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.RayIntersectionCliqueWanted` and
`WantedExt.Complexity.NPComplete.SegmentIntersectionCliqueWanted` use, moved here from the first
module so that their proofs can import it from `CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique

/-- The integer `p - q` encoded by the pair `(p, q)`. -/
def toInt (z : ℕ × ℕ) : ℤ := (z.1 : ℤ) - z.2

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique
