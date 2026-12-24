/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import CSLibExt.Complexity.NPComplete.PlanarKMeansDefs

/-!
# Definitions moved from `UnitDiskDominatingSetWanted`

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.UnitDiskDominatingSetWanted` and the modules
importing it use, moved here from that module so that their proofs can import them from
`CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet

open MetaMathlibExt.Complexity.NPComplete.PlanarKMeans (RatCode point)

/-- The unit disk graph of a list of points: two distinct points are adjacent when their
Euclidean distance is at most `1`. -/
noncomputable def unitDiskGraph (P : List (RatCode × RatCode)) : SimpleGraph (Fin P.length) :=
  SimpleGraph.fromRel fun a b => dist (point P[a]) (point P[b]) ≤ 1

end MetaMathlibExt.Complexity.NPComplete.UnitDiskDominatingSet
