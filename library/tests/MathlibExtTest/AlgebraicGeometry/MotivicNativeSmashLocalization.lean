/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicNativeSmashLocalization

/-!
# Inverting a smashed motivic weak equivalence
-/

namespace MathlibExtTest.AlgebraicGeometry.MotivicNativeSmashLocalization

open CategoryTheory MathlibExt.AlgebraicGeometry
open FiniteTransferProductModels MotivicStandardSchemes PointedMotivicModels PointedMotivicQuotients
open WantedExt.AlgebraicGeometry.MotivicCanonicalPowerWanted (nativeSmashLocalization)

variable {k : Type} [Field k] [PerfectField k] {P : SmoothProductSystem k} (A : StandardSchemes P)

example (W : PointedSpaces (k := k)) {X Y : PointedSpaces (k := k)} (f : X ⟶ Y)
    (hf : MotivicWeakEquivalence A f) : IsIso ((motivicQ A).map (smashMap f (𝟙 W))) :=
  nativeSmashLocalization (A := A) W f hf

end MathlibExtTest.AlgebraicGeometry.MotivicNativeSmashLocalization
