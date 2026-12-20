/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.RelativeCyclicGluingMap

/-!
# Tests for the relative negative-cyclic gluing map
-/

@[expose] public section

namespace MathlibExtTest.Algebra.Homology.RelativeCyclicGluingMap

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.RelativeCyclicGluing
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable {k : Type u} [Field k] {A B C X Y Z : Cochains k} (e : A ⟶ X) (f : B ⟶ X)
  (g : B ⟶ Y) (h : C ⟶ Y) (i : X ⟶ Z) (j : Y ⟶ Z) (comm : f ≫ i = g ≫ j)

/-- In every degree the gluing map is the fixed gluing degree map. -/
example (r : ℤ) :
    (relative_negative_cyclic_gluing k A B C X Y Z e f g h i j comm).map.f r =
      gluingDegree e f g h i j r :=
  rfl

/-- The gluing map is a cochain map. -/
example (r : ℤ) :
    gluingDegree e f g h i j r ≫ (compositeRelative e h i j).d r (r + 1) =
      (compatibleComplex e f g h).d r (r + 1) ≫ gluingDegree e f g h i j (r + 1) :=
  (relative_negative_cyclic_gluing k A B C X Y Z e f g h i j comm).map.comm r (r + 1)

/-- A compatible class glues to a class of the composed cospan's relative complex. -/
example {n : ℤ} (a : CompatibleClass e f g h n) :
    gluedClass (relative_negative_cyclic_gluing k A B C X Y Z e f g h i j comm) a =
      a ≫ (relative_negative_cyclic_gluing k A B C X Y Z e f g h i j comm).map :=
  rfl

end MathlibExtTest.Algebra.Homology.RelativeCyclicGluingMap
