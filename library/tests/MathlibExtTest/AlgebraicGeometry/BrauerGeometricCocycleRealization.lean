/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BrauerGeometricCocycleRealization

open CategoryTheory AlgebraicGeometry BrauerCoefficients BrauerEvaluation
open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

variable (K : Type) [Field K] (c : TwoCocycles K)

example (g h i : Field.absoluteGaloisGroup K) :
    let r := source_geometric_cocycle_realization K c
    unitPointValue (cechGeometricPoint r.chart 2 ![g, h, i]) r.unitsSection =
      ((TopRep.homogeneousCochains (unitsRep K)).iCycles 2 c).val g h i :=
  (source_geometric_cocycle_realization K c).point_values g h i

example :
    let r := source_geometric_cocycle_realization K c
    r.cochain.f (-2) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-2) gmSheaf).hom =
        (cechDegreeTwoIso r.chart).hom ≫ unitSectionMap _ r.unitsSection :=
  (source_geometric_cocycle_realization K c).cochain_component

example : QuasiIso (geometricCechAugmentation
    (source_geometric_cocycle_realization K c).chart) :=
  (source_geometric_cocycle_realization K c).augmentation_quasiIso

noncomputable example : GmH2 (Spec (.of K)) :=
  geometricCechClass (source_geometric_cocycle_realization K 0)
