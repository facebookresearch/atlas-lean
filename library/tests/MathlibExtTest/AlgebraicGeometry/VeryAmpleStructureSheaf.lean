/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.VeryAmpleStructureSheaf

@[expose] public section

open CategoryTheory AlgebraicGeometry

open WantedExt.AlgebraicGeometry.VeryAmpleStructureSheafWanted

universe u

/-- The statement of the page, with the hypotheses as the source states them. -/
private theorem exactSource (k : Type u) [Field k] (X : Scheme.{u}) [IsReduced X]
    [ConnectedSpace X] (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (hveryAmple : Scheme.Modules.ClosedImmersionBySections
      (SheafOfModules.unit X.ringCatSheaf) f) : Subsingleton X :=
  subsingleton_of_veryAmple_structureSheaf k X f hveryAmple

/-- Two points of such a scheme coincide. -/
private theorem points_eq (k : Type u) [Field k] (X : Scheme.{u}) [IsReduced X]
    [ConnectedSpace X] (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]
    (hveryAmple : Scheme.Modules.ClosedImmersionBySections
      (SheafOfModules.unit X.ringCatSheaf) f) (x y : X) : x = y :=
  (subsingleton_of_veryAmple_structureSheaf k X f hveryAmple).elim x y
