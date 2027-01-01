/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ProperDecompositionProperImage

/-!
# Tests for the proper direct image of the constant sheaf

Check the direct image under a closed immersion, the cohomology sheaves of the direct image under a
proper morphism, and the complex underlying `properImage`.
-/

noncomputable section

namespace MathlibExtTest.AlgebraicGeometry.ProperDecompositionProperImage

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.ConstructibleComplexes (normalizedDirectImage)
open WantedExt.AlgebraicGeometry.ProperDecompositionWanted

attribute [local instance] HasDerivedCategory.standard

-- The direct image of the constant sheaf under a closed immersion.
example (Z Y : ComplexScheme) [IsComplexVariety Z] [IsComplexVariety Y] (i : Z ⟶ Y)
    [IsClosedImmersion i.left] : boundedConstructible Y (normalizedDirectImage ℚ Z Y i 0) :=
  normalizedDirectImage_constructible Z Y 0 i

variable (X Y : ComplexScheme) [IsComplexVariety X] [IsComplexVariety Y] (d : ℕ) (f : X ⟶ Y)
  [IsProper f.left]

-- The cohomology sheaves vanish outside a bounded range of degrees.
example : ∃ a b : ℤ, ∀ j : ℤ, j < a ∨ b < j →
    IsZero ((DerivedCategory.homologyFunctor _ j).obj (normalizedDirectImage ℚ X Y f d)) :=
  (normalizedDirectImage_constructible X Y d f).1

-- The complex underlying `properImage` is the direct image.
example : (properImage X Y d f).obj = normalizedDirectImage ℚ X Y f d := rfl

end MathlibExtTest.AlgebraicGeometry.ProperDecompositionProperImage
