/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Group.CharZeroSmooth

/-!
# Tests for smoothness of group schemes in characteristic zero
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.Group.CharZeroSmooth

open _root_.AlgebraicGeometry CategoryTheory MonObj CartesianMonoidalCategory

/-- A group scheme locally of finite type over `ℚ` is smooth. -/
example {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of ℚ)) [LocallyOfFiniteType g]
    [GrpObj (Over.mk g)] : Smooth g :=
  smooth_of_grpObj_of_charZero ℚ g

/-- `RelativeGroupLaw.ofGrpObj` multiplies points over a test scheme with the group
object's multiplication. -/
example {R : Type} [CommRing R] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of R))
    [GrpObj (Over.mk g)] {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R))
    (a b : Over.mk t ⟶ Over.mk g) :
    (RelativeGroupLaw.ofGrpObj g).mul t a b = lift a b ≫ μ :=
  rfl

/-- Its unit and inverse are the group object's unit and inverse. -/
example {R : Type} [CommRing R] {G : Scheme.{0}} (g : G ⟶ Spec (CommRingCat.of R))
    [GrpObj (Over.mk g)] {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R))
    (a : Over.mk t ⟶ Over.mk g) :
    (RelativeGroupLaw.ofGrpObj g).one t = toUnit (Over.mk t) ≫ η ∧
      (RelativeGroupLaw.ofGrpObj g).inv t a = a ≫ ι :=
  ⟨rfl, rfl⟩

end MathlibExtTest.AlgebraicGeometry.Group.CharZeroSmooth
