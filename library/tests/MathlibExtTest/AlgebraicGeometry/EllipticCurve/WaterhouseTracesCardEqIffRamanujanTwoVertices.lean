/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.WaterhouseTracesCardEqIffRamanujanTwoVertices
import Mathlib.FieldTheory.Finite.GaloisField

namespace MathlibExtTest.AlgebraicGeometry.EllipticCurve.OrdinaryPointCounts

open MetaMathlibExt

/-- Over the field of order 27, six loops at each vertex and sixteen connecting edges
realize an ordinary point count with negative trace. -/
example : ∃ W : WeierstrassCurve (GaloisField 3 3), W.IsElliptic ∧
    Int.gcd W.toAffine.frobeniusTrace 3 = 1 ∧ Nat.card W.toAffine.Point = 32 ∧ 4 ∣ 32 := by
  apply (exists_ordinary_card_eq_iff_ramanujan_two_vertices (by decide) (by decide)
    (by decide) (GaloisField.card 3 3 (by decide)) 32).mpr
  exact ⟨6, 16, by decide⟩

/-- The count 28 satisfies the graph bound with seven loops and fourteen connecting edges,
but fails the ordinary congruence. -/
example : ¬ ∃ W : WeierstrassCurve (GaloisField 3 3), W.IsElliptic ∧
    Int.gcd W.toAffine.frobeniusTrace 3 = 1 ∧ Nat.card W.toAffine.Point = 28 ∧ 4 ∣ 28 := by
  intro h
  obtain ⟨_, m, hm, _, _, _, hmod⟩ := (exists_ordinary_card_eq_iff_ramanujan_two_vertices
    (by decide) (by decide) (by decide) (GaloisField.card 3 3 (by decide)) 28).mp h
  apply hmod
  rw [← hm]
  decide

end MathlibExtTest.AlgebraicGeometry.EllipticCurve.OrdinaryPointCounts
