/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions moved from `PlanarKMeansWanted`

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.PlanarKMeansWanted` and the modules
importing it use, moved here from that module so that their proofs can import them from
`CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarKMeans

/-- A rational number: the positive and negative parts of its numerator, and its denominator. -/
abbrev RatCode := (ℕ × ℕ) × ℕ

/-- The value of a rational code. -/
def RatCode.val (q : RatCode) : ℚ := ((q.1.1 : ℤ) - q.1.2 : ℤ) / (q.2 : ℚ)

/-- A point of the instance as an element of the Euclidean plane. -/
noncomputable def point (p : RatCode × RatCode) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(p.1.val : ℝ), (p.2.val : ℝ)]

end MetaMathlibExt.Complexity.NPComplete.PlanarKMeans
