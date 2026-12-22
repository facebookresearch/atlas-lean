/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.HermitianDuality
public import MathlibExt.CategoryTheory.InvolutiveDual

/-!
# The anti-equivalence given by specified adjoints

Swapping an adjointable pair twice is the identity. This supplies the natural
isomorphism and triangle identity for Atlas's involutive-dual interface. The
resulting anti-equivalence has the actual dagger functor as its forward
functor and that functor's `rightOp` as its inverse.

This concerns the category of specified adjointable pairs; the ambient dual
functor and its natural bidual map need not be invertible.
-/

@[expose] public section

universe v u

namespace CategoryTheory.HermitianDuality.HermitianObject

variable {C : Type u} [Category.{v} C]
  (D : Cᵒᵖ ⥤ C) (δ : 𝟭 C ⟶ D.rightOp ⋙ D)

/-- For `D : Cᵒᵖ ⥤ C` and natural `δ`, write `T = daggerFunctor D δ`.
The natural isomorphism `𝟭 (HermitianObject D δ) ≅ T.rightOp ⋙ T` has
`hom.app X = 𝟙 X` and `inv.app X = 𝟙 X`. Naturality is the equation
`f ≫ 𝟙 Y = 𝟙 X ≫ f.dagger.dagger`. Forward and inverse components compose to identities. -/
@[simps! hom_app inv_app]
def daggerBidualIso :
    𝟭 (HermitianObject D δ) ≅ (daggerFunctor D δ).rightOp ⋙ daggerFunctor D δ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f.dagger.dagger
    simp)

/-- For `D : Cᵒᵖ ⥤ C`, natural `δ`, `T = daggerFunctor D δ` and
`e = daggerBidualIso D δ`, the involutive-dual triangle is
`T.map (e.inv.app X).op ≫ e.inv.app (T.obj (op X)) = 𝟙 (T.obj (op X))` for every `X`.
The ambient map `δ` is not assumed invertible. -/
theorem isInvolutiveDual_daggerFunctor :
    Functor.IsInvolutiveDual (daggerFunctor D δ) (daggerBidualIso D δ) := by
  intro X
  change (𝟙 X : X ⟶ X).dagger ≫ 𝟙 X = 𝟙 X
  simp

/-- For `D : Cᵒᵖ ⥤ C` and natural `δ : 𝟭 C ⟶ D.rightOp ⋙ D`, the anti-equivalence
`(HermitianObject D δ)ᵒᵖ ≌ HermitianObject D δ` has forward functor
`T = daggerFunctor D δ` and inverse `T.rightOp`. It sends `f.op` forward to `f.dagger`
and sends `f` backward to `f.dagger.op`. Both forward and inverse components of its
unit and counit are identities; they satisfy the equivalence triangle identities.
No invertibility or triangle identity is assumed for the ambient `δ`. -/
def daggerEquivalence : (HermitianObject D δ)ᵒᵖ ≌ HermitianObject D δ :=
  Functor.dualityEquivalence (daggerFunctor D δ) (daggerBidualIso D δ)
    (isInvolutiveDual_daggerFunctor D δ)

/-- The forward functor of the dagger anti-equivalence is `daggerFunctor D δ`. -/
@[simp]
theorem daggerEquivalence_functor :
    (daggerEquivalence D δ).functor = daggerFunctor D δ := rfl

/-- The inverse functor of the dagger anti-equivalence is `(daggerFunctor D δ).rightOp`. -/
@[simp]
theorem daggerEquivalence_inverse :
    (daggerEquivalence D δ).inverse = (daggerFunctor D δ).rightOp := rfl

/-- For every opposite Hermitian object `X`, the forward unit component of the dagger
anti-equivalence is `𝟙 X`. -/
@[simp]
theorem daggerEquivalence_unitIso_hom_app (X : (HermitianObject D δ)ᵒᵖ) :
    (daggerEquivalence D δ).unitIso.hom.app X = 𝟙 X := rfl

/-- For every opposite Hermitian object `X`, the inverse unit component of the dagger
anti-equivalence is `𝟙 X`. -/
@[simp]
theorem daggerEquivalence_unitIso_inv_app (X : (HermitianObject D δ)ᵒᵖ) :
    (daggerEquivalence D δ).unitIso.inv.app X = 𝟙 X := rfl

/-- For every Hermitian object `X`, the forward counit component of the dagger
anti-equivalence is `𝟙 X`. -/
@[simp]
theorem daggerEquivalence_counitIso_hom_app (X : HermitianObject D δ) :
    (daggerEquivalence D δ).counitIso.hom.app X = 𝟙 X := rfl

/-- For every Hermitian object `X`, the inverse counit component of the dagger
anti-equivalence is `𝟙 X`. -/
@[simp]
theorem daggerEquivalence_counitIso_inv_app (X : HermitianObject D δ) :
    (daggerEquivalence D δ).counitIso.inv.app X = 𝟙 X := rfl

end CategoryTheory.HermitianDuality.HermitianObject
