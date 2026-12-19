/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
public import MathlibExt.Topology.Category.TopCat.MappingCone
public import MathlibExt.Topology.Category.TopCat.Suspension

/-!
# Tests for Eilenberg–Steenrod homology theories, cones, and suspensions

* Forgetting the dimension axiom of integral singular homology and evaluating
  relative homology gives the relative singular homology functor.
* Absolute homology of the empty space vanishes for integral singular
  homology, viewed as a generalized theory.
* The cone height is `1` at the apex and `0` at the base of the cone on a
  point.
* The suspension of a point is the pushout defining it from the cone.
-/

@[expose] public section

/-- Forgetting the dimension axiom of integral singular homology and then
evaluating relative homology in degree `z` gives the relative singular
homology functor. -/
example (z : ℤ) :
    (TopPair.GeneralizedHomologyTheory.hₚFunctor z).obj
        (TopPair.OrdinaryHomologyTheory.forgetDimension.obj singularHomologyℤTheory) =
      AlgebraicTopology.relativeSingularHomologyIntFunctor AddCommGrpCat.{0}
        (AddCommGrpCat.of ℤ) z :=
  singularHomologyIntTheory_Hₚ _ _

/-- Absolute homology of the empty space vanishes for integral singular
homology, viewed as a generalized homology theory. -/
example (n : ℤ) :
    CategoryTheory.Limits.IsZero (((TopPair.OrdinaryHomologyTheory.forgetDimension.obj
      singularHomologyℤTheory).H n).obj (TopCat.of PEmpty)) :=
  TopPair.GeneralizedHomologyTheory.isZero_absolute_pempty _ n

/-- The cone height is `1` at the apex of the cone on a point. -/
example : TopCat.coneHeight (TopCat.of PUnit)
    (TopCat.conePoint (TopCat.of PUnit) PUnit.unit) = 1 :=
  TopCat.coneHeight_conePoint_apply _

/-- The cone height is `0` at the base of the cone on a point. -/
example (x : TopCat.of PUnit) : TopCat.coneHeight (TopCat.of PUnit)
    (TopCat.coneBase (TopCat.of PUnit) x) = 0 :=
  TopCat.coneHeight_coneBase_apply _ x

/-- The underlying space of the suspension of a point is the pushout defining
it from the cone. -/
example : (TopCat.suspensionFunctor.obj (TopCat.of PUnit)).right =
    CategoryTheory.Limits.pushout (TopCat.isTerminalPUnit.from (TopCat.of PUnit))
      (TopCat.coneBase (TopCat.of PUnit)) :=
  TopCat.suspensionFunctor_obj_right _
