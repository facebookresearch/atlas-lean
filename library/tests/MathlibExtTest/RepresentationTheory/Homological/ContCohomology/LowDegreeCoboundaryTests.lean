/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.LowDegreeCoboundary

/-!
# Tests for degree-one continuous coboundaries

These tests pin the explicit coboundary formula and its zero cohomology class.
-/

open CategoryTheory TopRep ContRepresentation

universe u v w

namespace MathlibExtTest.ContinuousCoboundary

variable {k : Type u} {G : Type v} [Ring k] [TopologicalSpace k]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (X : TopRep.{max v w} k G)

example (x : X) (hx : Continuous (fun g : G => X.ρ g x)) (g h : G) :
    ((X.homogeneousCochains).iCycles 1
      (ContinuousCohomology.homogeneousOneCoboundary X x hx)).1 g h =
        X.ρ h x - X.ρ g x :=
  ContinuousCohomology.homogeneousOneCoboundary_apply X x hx g h

example (x : X) (hx : Continuous (fun g : G => X.ρ g x)) :
    ContinuousCohomology.oneCocycleClassHom X
      (ContinuousCohomology.homogeneousOneCoboundary X x hx) = 0 :=
  ContinuousCohomology.oneCocycleClassHom_homogeneousOneCoboundary X x hx

example (z z' : ContinuousCohomology.cocycles X 1) (x : X)
    (hx : Continuous (fun g : G => X.ρ g x))
    (h : z - z' = ContinuousCohomology.homogeneousOneCoboundary X x hx) :
    ContinuousCohomology.oneCocycleClassHom X z =
      ContinuousCohomology.oneCocycleClassHom X z' :=
  ContinuousCohomology.oneCocycleClassHom_eq_of_sub_eq_homogeneousOneCoboundary
    X z z' x hx h

end MathlibExtTest.ContinuousCoboundary
