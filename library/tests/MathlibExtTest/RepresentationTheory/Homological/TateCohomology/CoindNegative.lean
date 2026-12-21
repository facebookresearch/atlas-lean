/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.TateCohomology.CoindNegative

/-! Tests for `MathlibExt.RepresentationTheory.Homological.TateCohomology.CoindNegative`. -/

namespace TateCohomologyCoindNegativeTest

open CategoryTheory Rep

#check @TateCohomology.coindIsoNeg

/-- Shapiro's isomorphism in Tate degree `-2` (`n = 1`). -/
noncomputable example {k G : Type} [CommRing k] [Group G] [Fintype G] (H : Subgroup G)
    [Fintype H] (B : Rep.{0} k H) :
    tateCohomology (coind H.subtype B) (-2) ≅ tateCohomology B (-2) :=
  TateCohomology.coindIsoNeg H B 1

/-- A Tate cohomology group of `Coind_H^G B` in degree `≤ -2` vanishes when that of `B` does. -/
example {k G : Type} [CommRing k] [Group G] [Fintype G] (H : Subgroup G) [Fintype H]
    (B : Rep.{0} k H) (n : ℕ) [NeZero n]
    (h : Limits.IsZero (tateCohomology B (-(n + 1 : ℤ)))) :
    Limits.IsZero (tateCohomology (coind H.subtype B) (-(n + 1 : ℤ))) :=
  h.of_iso (TateCohomology.coindIsoNeg H B n)

end TateCohomologyCoindNegativeTest
