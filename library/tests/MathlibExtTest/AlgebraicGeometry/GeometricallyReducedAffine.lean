/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.GeometricallyReducedAffine

open AlgebraicGeometry CategoryTheory

#check @AlgebraicGeometry.GeometricallyReduced.comp_of_isOpenImmersion
#check @AlgebraicGeometry.isGeometricallyReduced_of_geometricallyReduced
#check @AlgebraicGeometry.isGeometricallyReduced_sections_of_isAffineOpen

-- The instance applies to an open immersion followed by a geometrically reduced morphism.
example {X Y Z : Scheme} (g : X ⟶ Y) (f : Y ⟶ Z) [IsOpenImmersion g] [GeometricallyReduced f] :
    GeometricallyReduced (g ≫ f) := inferInstance
