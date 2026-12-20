/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.NullHomotopy

/-!
# The projection from the double cofiber

The second cofiber map and its specified nullhomotopy across the first
map define a morphism from the cofiber of the first map to the cofiber
of β. Its four coordinate values are zero on the oldest source term,
identity on the intermediate target, α on the next source term, and
identity on the final target. The projection is induced by the cofiber
universal property, so its chain-map equation is not an extra hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace HomologicalComplex.CofiberComposition

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)

/-- The specified nullhomotopy induces the projection from the double cofiber. -/
def projection : homotopyCofiber (first α β) ⟶ homotopyCofiber β :=
  homotopyCofiber.desc (first α β) (second α β) (firstSecondNullHomotopy α β)

/-- The projection restricts to the second cofiber map on the right inclusion. -/
@[reassoc] theorem inr_projection :
    homotopyCofiber.inr (first α β) ≫ projection α β = second α β :=
  homotopyCofiber.inr_desc _ _ _

/-- The outer left inclusion reads the explicit nullhomotopy component. -/
@[reassoc] theorem inlX_projection (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX (first α β) i j hji ≫ (projection α β).f j =
      homotopyComponent α β i j := by
  simp [projection, homotopyCofiber.inlX_desc_f,
    firstSecondNullHomotopy, compositeNullHomotopy]

/-- The outer right inclusion reads the second cofiber map. -/
@[reassoc] theorem inrX_projection (i : ℤ) :
    homotopyCofiber.inrX (first α β) i ≫ (projection α β).f i = (second α β).f i :=
  homotopyCofiber.inrX_desc_f _ _ _ i

/-- The oldest shifted source coordinate is killed by the projection. -/
@[reassoc] theorem inlX_inlX_projection (i j k : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i)
    (hkj : (ComplexShape.down ℤ).Rel k j) :
    homotopyCofiber.inlX α i j hji ≫
      homotopyCofiber.inlX (first α β) j k hkj ≫ (projection α β).f k = 0 := by
  rw [inlX_projection, inlX_homotopyComponent]

/-- The intermediate target coordinate survives as the shifted source of β. -/
@[reassoc] theorem inrX_inlX_projection (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inrX α i ≫
      homotopyCofiber.inlX (first α β) i j hji ≫ (projection α β).f j =
        homotopyCofiber.inlX β i j hji := by
  rw [inlX_projection, inrX_homotopyComponent]

/-- The second shifted source coordinate retains α before the inclusion. -/
@[reassoc] theorem inlX_inrX_projection (i j : ℤ)
    (hji : (ComplexShape.down ℤ).Rel j i) :
    homotopyCofiber.inlX (α ≫ β) i j hji ≫
      homotopyCofiber.inrX (first α β) j ≫ (projection α β).f j =
        α.f i ≫ homotopyCofiber.inlX β i j hji := by
  rw [inrX_projection, inlX_second]

/-- The final target coordinate survives by the identity. -/
@[reassoc] theorem inrX_inrX_projection (i : ℤ) :
    homotopyCofiber.inrX (α ≫ β) i ≫
      homotopyCofiber.inrX (first α β) i ≫ (projection α β).f i =
        homotopyCofiber.inrX β i := by
  rw [inrX_projection, inrX_second]

end HomologicalComplex.CofiberComposition
