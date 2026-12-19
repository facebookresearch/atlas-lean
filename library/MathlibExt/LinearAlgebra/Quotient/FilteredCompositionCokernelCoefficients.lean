/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCokernelMaps
public import MathlibExt.LinearAlgebra.Quotient.FilteredCompositionCoefficients

/-!
# Coefficient actions on composition cokernels

A ring of coefficient operators preserving the original filtrations acts on
the actual comparison cokernel. The earned residual isomorphism transports
the existing residual representation, and its action agrees with the native
cokernel map of the original coefficient square. Multiplication keeps the
order of the two coefficient operators.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uR uB uM uN uP

namespace LinearMap

variable {R : Type uR} [Ring R] {B : Type uB} [Ring B]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]
  (f : M →ₗ[R] N) (g : N →ₗ[R] P)
  (F : Submodule R M) (G : Submodule R N) (H : Submodule R P)
  (θM : B →+* Module.End R M) (θN : B →+* Module.End R N)
  (θP : B →+* Module.End R P)
  (hθf : ∀ b, f.comp (θM b) = (θN b).comp f)
  (hθg : ∀ b, g.comp (θN b) = (θP b).comp g)
  (hF : ∀ b, F ≤ F.comap (θM b))
  (hG : ∀ b, G ≤ G.comap (θN b))
  (hH : ∀ b, H ≤ H.comap (θP b))
  (hsource : F ≤ G.comap f) (htarget : G ≤ H.comap g)

/-- The coefficient representation on the actual chosen comparison cokernel. -/
def compositionCokernelCoefficientRepresentation :
    B →+* Module.End R
      (cokernel (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget))) :=
  let e := f.compositionResidualCokernelIso g F G H hsource htarget
  e.symm.toLinearEquiv.conjRingEquiv.toRingHom.comp
    (f.compositionResidualRepresentation g F G H θM θN θP hθf hθg hF hG hH)

/-- Transported coefficients agree with the native map of the coefficient square. -/
theorem compositionCokernelCoefficientRepresentation_eq_map (b : B) :
    ModuleCat.ofHom
        (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
          hθf hθg hF hG hH hsource htarget b) =
      (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).
        cokernelMap htarget htarget := by
  let e := f.compositionResidualCokernelIso g F G H hsource htarget
  let S := f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b
  have hconj : ModuleCat.ofHom
      (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
        hθf hθg hF hG hH hsource htarget b) =
      e.hom ≫ ModuleCat.ofHom S.residualMap ≫ e.inv := by
    apply ModuleCat.hom_ext
    rfl
  rw [hconj]
  apply (cancel_mono e.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (S.residualCokernelIso_naturality hsource hsource htarget htarget).symm

/-- The native projection intertwines coefficients before and after taking the cokernel. -/
@[reassoc]
theorem compositionCokernelCoefficientRepresentation_π (b : B) :
    cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget)) ≫
        ModuleCat.ofHom
          (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
            hθf hθg hF hG hH hsource htarget b) =
      ModuleCat.ofHom
          (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).
            compositeSquare.obstructionMap ≫
        cokernel.π (ModuleCat.ofHom (f.compositionObstructionMap g F G H htarget)) := by
  rw [compositionCokernelCoefficientRepresentation_eq_map]
  exact (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).
    cokernelMap_π htarget htarget

/-- The canonical residual isomorphism is coefficient-linear. -/
@[reassoc]
theorem compositionResidualCokernelIso_coefficient (b : B) :
    ModuleCat.ofHom
        (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
          hθf hθg hF hG hH hsource htarget b) ≫
        (f.compositionResidualCokernelIso g F G H hsource htarget).hom =
      (f.compositionResidualCokernelIso g F G H hsource htarget).hom ≫
        ModuleCat.ofHom
          (f.compositionResidualRepresentation g F G H θM θN θP hθf hθg hF hG hH b) := by
  rw [compositionCokernelCoefficientRepresentation_eq_map]
  exact (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).
    residualCokernelIso_naturality hsource hsource htarget htarget

/-- The inverse residual isomorphism is coefficient-linear as well. -/
@[reassoc]
theorem compositionResidualCokernelIso_inv_coefficient (b : B) :
    (f.compositionResidualCokernelIso g F G H hsource htarget).inv ≫
        ModuleCat.ofHom
          (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
            hθf hθg hF hG hH hsource htarget b) =
      ModuleCat.ofHom
          (f.compositionResidualRepresentation g F G H θM θN θP hθf hθg hF hG hH b) ≫
        (f.compositionResidualCokernelIso g F G H hsource htarget).inv := by
  rw [compositionCokernelCoefficientRepresentation_eq_map]
  exact (f.compositionCoefficientSquare g F G H θM θN θP hθf hθg hF hG hH b).
    residualCokernelIso_inv_naturality hsource hsource htarget htarget

/-- The coefficient unit acts as the identity on the chosen cokernel. -/
theorem compositionCokernelCoefficientRepresentation_one :
    ModuleCat.ofHom
        (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
          hθf hθg hF hG hH hsource htarget 1) = 𝟙 _ := by
  apply ModuleCat.hom_ext
  exact (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
    hθf hθg hF hG hH hsource htarget).map_one

/-- Multiplication acts in its original order, with the right factor applied first. -/
theorem compositionCokernelCoefficientRepresentation_mul (a b : B) :
    ModuleCat.ofHom
        (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
          hθf hθg hF hG hH hsource htarget (a * b)) =
      ModuleCat.ofHom
          (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
            hθf hθg hF hG hH hsource htarget b) ≫
        ModuleCat.ofHom
          (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
            hθf hθg hF hG hH hsource htarget a) := by
  apply ModuleCat.hom_ext
  exact (f.compositionCokernelCoefficientRepresentation g F G H θM θN θP
    hθf hθg hF hG hH hsource htarget).map_mul a b

end LinearMap
