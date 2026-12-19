/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.SplittingHomKernel

/-!
# Endpoint coordinates for split-row morphisms

The maps c(x)=(x⋆r,x⋆g) and j(a,b)=a⋆f+b⋆σ are additive and inverse. Their formulas agree
with the canonical splitting isomorphism θ : S₂ ≅ S₁ ⊞ S₃.

Let C be preadditive and let S₁ → S₂ → S₃ be a short complex with splitting s.
Write f : S₁ → S₂, g : S₂ → S₃, r : S₂ → S₁ and σ : S₃ → S₂ for its maps,
retraction and section. Composition x⋆y means y∘x.

-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace CategoryTheory.ShortComplex.Splitting

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {S : ShortComplex C} (s : S.Splitting) (P : C)

/-- The morphism to the middle object has retraction and last-endpoint Hom coordinates.

\(c_{s,P}(x)=(x\star r,x\star g)\).

Source: derived here. -/
def homCoordinates : (P ⟶ S.X₂) →+ (P ⟶ S.X₁) × (P ⟶ S.X₃) where
  toFun x := (x ≫ s.r, x ≫ S.g)
  map_zero' := by
    apply Prod.ext <;> exact Limits.zero_comp
  map_add' x y := by
    apply Prod.ext <;> exact Preadditive.add_comp _ _ _ _ _ _

/-- The inclusion and section reconstruct two Hom coordinates.

\(j_{s,P}(a,b)=a\star f+b\star\sigma\).

Source: derived here. -/
def homReconstruction : (P ⟶ S.X₁) × (P ⟶ S.X₃) →+ (P ⟶ S.X₂) where
  toFun x := x.1 ≫ S.f + x.2 ≫ s.s
  map_zero' := by simp only [Prod.fst_zero, Prod.snd_zero, Limits.zero_comp, add_zero]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Preadditive.add_comp]
    abel

/-- The reconstruction recovers every morphism to the middle object from its coordinates.

\(j_{s,P}(c_{s,P}(x))=x\).

Source: derived here. -/
theorem homReconstruction_coordinates (x : P ⟶ S.X₂) :
    homReconstruction s P (homCoordinates s P x) = x :=
  (hom_decomposition s P x).symm

/-- The coordinates recover both endpoint morphisms, to the first and third objects,
from their reconstruction.

\(c_{s,P}(j_{s,P}(a,b))=(a,b)\).

Source: derived here. -/
theorem homCoordinates_reconstruction (x : (P ⟶ S.X₁) × (P ⟶ S.X₃)) :
    homCoordinates s P (homReconstruction s P x) = x := by
  apply Prod.ext
  · change (x.1 ≫ S.f + x.2 ≫ s.s) ≫ s.r = x.1
    rw [Preadditive.add_comp, Category.assoc, s.f_r, Category.comp_id,
      Category.assoc, s.s_r, Limits.comp_zero, add_zero]
  · change (x.1 ≫ S.f + x.2 ≫ s.s) ≫ S.g = x.2
    rw [Preadditive.add_comp, Category.assoc, S.zero, Limits.comp_zero,
      Category.assoc, s.s_g, Category.comp_id, zero_add]

variable [HasBinaryBiproduct S.X₁ S.X₃]

/-- The morphism coordinates agree with the existing binary-biproduct splitting chart.

\(c_{s,P}(x)=(x\star\theta_s\star\pi_1,x\star\theta_s\star\pi_2)\).

Source: derived here. -/
theorem homCoordinates_biproduct (x : P ⟶ S.X₂) :
    homCoordinates s P x =
      (x ≫ (s.isoBinaryBiproduct).hom ≫ biprod.fst,
        x ≫ (s.isoBinaryBiproduct).hom ≫ biprod.snd) := by
  apply Prod.ext
  · change x ≫ s.r = x ≫ biprod.lift s.r S.g ≫ biprod.fst
    simp only [Category.assoc, biprod.lift_fst]
  · change x ≫ S.g = x ≫ biprod.lift s.r S.g ≫ biprod.snd
    simp only [Category.assoc, biprod.lift_snd]

/-- The endpoint reconstruction agrees with the existing split chart inverse.

\(j_{s,P}(a,b)=\langle a,b\rangle\star\theta_s^{-1}\).

Source: derived here. -/
theorem homReconstruction_biproduct
    (x : (P ⟶ S.X₁) × (P ⟶ S.X₃)) :
    homReconstruction s P x =
      biprod.lift x.1 x.2 ≫ (s.isoBinaryBiproduct).inv := by
  change x.1 ≫ S.f + x.2 ≫ s.s =
    biprod.lift x.1 x.2 ≫ biprod.desc S.f s.s
  exact (biprod.lift_desc).symm

end CategoryTheory.ShortComplex.Splitting
