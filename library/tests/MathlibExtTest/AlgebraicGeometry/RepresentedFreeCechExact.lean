/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.RepresentedFreeCechExact

open CategoryTheory AlgebraicGeometry BrauerEvaluation Opposite

example {K : Type} [Field K] (P : GaloisCechChart K) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap (geometricCechAugmentation P) n) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap]
  exact (geometricCechAugmentation_quasiIso P).quasiIsoAt n

example {X Y : Scheme.{0}} (p : X ⟶ Y) (s : unitsPresheaf.obj (op Y)) :
    representedFreeEquiv X gmSheaf (representedFreeSheaf.map p ≫ unitSectionMap Y s) =
      gmSheaf.obj.map p.op (unitSection Y s) := by
  rw [representedFreeEquiv_map, representedFreeEquiv_unitSectionMap]
