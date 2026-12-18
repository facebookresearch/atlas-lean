/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalInvisibleIdealMiddleMultiplication
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.RingTheory.Ideal.Operations

/-!
# An original square-zero natural defect has a square-zero native invisible ideal

The original image-to-coimage transition vanishes when the actual
defect is square-zero. Its faithful middle-factor multiplication
then proves that every product in the native invisible ideal is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.SquareZeroBoundary

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryObservation

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [Abelian C]

/-- **The original square-zero defect has zero native image-to-coimage transition.**
Fix an abelian category \(C\) with its original preadditive structure,
an actual natural identity coefficient \(D\), and original object \(X\).
Write \(d=D_X\) and \(I_D\) for its actual native invisible endomorphism ideal.

For actual \(d:X\to X\) with \(d^2=0\), its original native image
inclusion factors through \(\ker d\). Thus \(\iota_{\mathrm{im}\,d}\pi_{\mathrm{coim}\,d}=0\).
All maps are the original native image, kernel and coimage maps.

Source: derived here.
-/
theorem squareZero_image_coimage_transition {X : C} (d : X ⟶ X) (hd : d ≫ d = 0) :
    Abelian.image.ι d ≫ Abelian.coimage.π d = 0 := by
  have hi : Abelian.image.ι d ≫ d = 0 := Abelian.image_ι_comp_eq_zero hd
  calc
    Abelian.image.ι d ≫ Abelian.coimage.π d =
        (kernel.lift d (Abelian.image.ι d) hi ≫ kernel.ι d) ≫
          Abelian.coimage.π d := by rw [kernel.lift_ι]
    _ = kernel.lift d (Abelian.image.ι d) hi ≫
        (kernel.ι d ≫ cokernel.π (kernel.ι d)) := Category.assoc _ _ _
    _ = 0 := by rw [cokernel.condition, comp_zero]

/-- **Every original invisible-ideal product is zero for a square-zero defect.**
Fix an abelian category \(C\) with its original preadditive structure,
an actual natural identity coefficient \(D\), and original object \(X\).
Write \(d=D_X\) and \(I_D\) for its actual native invisible endomorphism ideal.

For the original natural family \(D\), object \(X\), and actual \(D_X^2=0\),
the faithful middle-factor product is zero because its original image-to-coimage transition is zero.
Hence original endomorphisms \(f,g\in I_D\) satisfy \(fg=0\).

Source: derived here.
-/
theorem squareZero_boundaryInvisible_product (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (hd : D.app X ≫ D.app X = 0) (f g : boundaryInvisibleIdeal D X) : f.val * g.val = 0 := by
  have hm := invisibleIdealMiddleProbe_mul D X f g
  rw [squareZero_image_coimage_transition (D.app X) hd, zero_comp, comp_zero] at hm
  have hz := (invisibleIdealMiddleProbe_zero_iff D X
    ⟨f.val * g.val, invisibleIdeal_product_mem D X f g⟩).mp hm
  exact congrArg Subtype.val hz

/-- **The actual invisible ideal square is the zero ideal.**
Fix an abelian category \(C\) with its original preadditive structure,
an actual natural identity coefficient \(D\), and original object \(X\).
Write \(d=D_X\) and \(I_D\) for its actual native invisible endomorphism ideal.

For the same original \(D,X,hd\), the native ideal equation is \(I_D I_D=0\).
It is derived from actual products of original ideal elements, not assumed as an outcome.

Source: derived here.
-/
theorem squareZero_boundaryInvisible_ideal_mul (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (hd : D.app X ≫ D.app X = 0) :
    boundaryInvisibleIdeal D X * boundaryInvisibleIdeal D X = ⊥ := by
  apply le_antisymm
  · apply Ideal.mul_le.mpr
    intro f hf g hg
    change f * g = 0
    exact squareZero_boundaryInvisible_product D X hd ⟨f, hf⟩ ⟨g, hg⟩
  · exact bot_le

/-- **Each original invisible coefficient is square-zero.**
Fix an abelian category \(C\) with its original preadditive structure,
an actual natural identity coefficient \(D\), and original object \(X\).
Write \(d=D_X\) and \(I_D\) for its actual native invisible endomorphism ideal.

The actual ideal product theorem gives \(f^2=0\) for original \(f\in I_D\),
retaining the original native endomorphism and its multiplication order.

Source: derived here.
-/
theorem squareZero_boundaryInvisible_element (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (hd : D.app X ≫ D.app X = 0) (f : boundaryInvisibleIdeal D X) : f.val ^ 2 = 0 := by
  rw [pow_two]
  exact squareZero_boundaryInvisible_product D X hd f f

end MathlibExt.SquareZeroBoundary
